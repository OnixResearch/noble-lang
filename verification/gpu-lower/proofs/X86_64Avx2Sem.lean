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

/-! ## 5. Parameterized Standalone PIC AVX2 Byte-Class Template & Structural Extractor (`GPU-HW-50A`) -/

/-- Explicit linear fuel function for AVX2 + scalar-tail binaries (`baseFuel + n * bodyBudget`). -/
@[simp] def avx2LinearFuel (baseFuel bodyBudget : Nat) (n : Nat) : Nat :=
  baseFuel + n * bodyBudget

/-- Unbounded arbitrary-`n` AVX2 binary translation validation refinement relation:
for EVERY universally quantified System V AMD64 initial state `init`, EVERY initial `YMM0..YMM15`
state `ymmInit`, and EVERY length `n < 2^62` satisfying `unboundedPrecond init n outBytes`,
`bytes` terminates cleanly within `fuelFn n.toNat` steps with exact `RAX` + byte-for-byte
memory equivalence, caller-memory frame preservation, all 6 callee-saved GPRs preserved,
balanced `RSP' = rsp0 + 8`, and intact `retPc = retAddr`. -/
def memAbiRefinesAvx2Unbounded
    (bytes : List UInt8)
    (spec : MemAbiInitState → BitVec 64 → (BitVec 64 × Mem))
    (writable : MemAbiInitState → List MemRange)
    (outBytes : BitVec 64)
    (fuelFn : Nat → Nat) : Prop :=
  ∀ (init : MemAbiInitState) (ymmInit : YmmReg → Ymm) (n : BitVec 64),
    unboundedPrecond init n outBytes →
    ∃ post,
      execX86Avx2Abi bytes (writable init) (fuelFn n.toNat)
        { base := init, ymmInit := ymmInit } = some post ∧
      post.rax = (spec init n).1 ∧
      (∀ addr : BitVec 64, post.mem addr = (spec init n).2 addr) ∧
      memFramePreserved init.mem0 post.mem (writable init) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr

/-- Primary consumer theorem proposition for `pcc_mem.rs --proof-mode avx2-unbounded`:
takes ONLY raw `.text` bytes, parsed `NobleMemSem.MemProgram`, `outBytes`, and `fuelFn` —
ZERO hand-coded per-kernel Lean specifications! -/
abbrev memAbiRefinesAvx2UnboundedProg
    (bytes : List UInt8) (prog : MemProgram)
    (outBytes : BitVec 64) (fuelFn : Nat → Nat) : Prop :=
  memAbiRefinesAvx2Unbounded bytes
    (evalMemProgramUnboundedSpec prog)
    (fun init => [(init.rsi, outBytes)])
    outBytes
    fuelFn

/-- Exact 4 parameterized immediate constants inside the verified 231-byte standalone PIC AVX2
byte-class scanner template:
- `loTblLo64`   : bytes `[0x28..0x2F]` (decimal `40..47`, 8-byte LE `movabs rcx, imm64`) — low-nibble LUT lanes `0..7`
- `loTblHi64`   : bytes `[0x37..0x3E]` (decimal `55..62`, 8-byte LE `movabs rcx, imm64`) — low-nibble LUT lanes `8..15`
- `hiTblU32`    : bytes `[0x4F..0x52]` (decimal `79..82`, 4-byte LE `mov ecx, imm32`)    — high-nibble LUT lanes `0..3` (lanes `4..15` are `0`)
- `scalarMask64`: bytes `[0xB7..0xBE]` (decimal `183..190`, 8-byte LE `movabs r9, imm64`) — 64-bit scalar tail bitmask for bytes `< 64` -/
structure Avx2NibbleLutParams where
  loTblLo64    : BitVec 64
  loTblHi64    : BitVec 64
  hiTblU32     : BitVec 32
  scalarMask64 : BitVec 64
  deriving DecidableEq, Repr

@[simp] def byteAt64 (v : BitVec 64) (k : Nat) : UInt8 :=
  UInt8.ofBitVec (BitVec.extractLsb' (8 * k) 8 v)

@[simp] def byteAt32 (v : BitVec 32) (k : Nat) : UInt8 :=
  UInt8.ofBitVec (BitVec.extractLsb' (8 * k) 8 v)

private def reconstructU32Le (v : BitVec 32) : BitVec 32 :=
  BitVec.zeroExtend 32 (byteAt32 v 0).toBitVec |||
  (BitVec.zeroExtend 32 (byteAt32 v 1).toBitVec <<< 8#32) |||
  (BitVec.zeroExtend 32 (byteAt32 v 2).toBitVec <<< 16#32) |||
  (BitVec.zeroExtend 32 (byteAt32 v 3).toBitVec <<< 24#32)

private def reconstructU64Le (v : BitVec 64) : BitVec 64 :=
  let lo := BitVec.zeroExtend 32 (byteAt64 v 0).toBitVec |||
            (BitVec.zeroExtend 32 (byteAt64 v 1).toBitVec <<< 8#32) |||
            (BitVec.zeroExtend 32 (byteAt64 v 2).toBitVec <<< 16#32) |||
            (BitVec.zeroExtend 32 (byteAt64 v 3).toBitVec <<< 24#32)
  let hi := BitVec.zeroExtend 32 (byteAt64 v 4).toBitVec |||
            (BitVec.zeroExtend 32 (byteAt64 v 5).toBitVec <<< 8#32) |||
            (BitVec.zeroExtend 32 (byteAt64 v 6).toBitVec <<< 16#32) |||
            (BitVec.zeroExtend 32 (byteAt64 v 7).toBitVec <<< 24#32)
  BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32#64)

private theorem u32_of_le_bytes (v : BitVec 32) : reconstructU32Le v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [reconstructU32Le, byteAt32, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [hi, h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [hi, h8, h16, show i < 24 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [hi, h8, h16, h24, show ¬ (i - 8 < 8) by omega,
              show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
      · simp [hi, h8, h16, h24, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

private theorem byteAt64_lo (v : BitVec 64) (k : Nat) (hk : k < 4) :
    byteAt64 v k = byteAt32 (BitVec.extractLsb' 0 32 v) k := by
  simp only [byteAt64, byteAt32]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show 8 * k + i < 32 by omega]

private theorem byteAt64_hi (v : BitVec 64) (k : Nat) (hk : k < 4) :
    byteAt64 v (4 + k) = byteAt32 (BitVec.extractLsb' 32 32 v) k := by
  simp only [byteAt64, byteAt32]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show 8 * k + i < 32 by omega, show 32 + (8 * k + i) = 8 * (4 + k) + i by omega]

private theorem u64_of_le_bytes (v : BitVec 64) : reconstructU64Le v = v := by
  unfold reconstructU64Le
  rw [byteAt64_lo v 0 (by omega), byteAt64_lo v 1 (by omega),
      byteAt64_lo v 2 (by omega), byteAt64_lo v 3 (by omega),
      byteAt64_hi v 0 (by omega), byteAt64_hi v 1 (by omega),
      byteAt64_hi v 2 (by omega), byteAt64_hi v 3 (by omega)]
  change BitVec.zeroExtend 64 (reconstructU32Le (BitVec.extractLsb' 0 32 v)) |||
         (BitVec.zeroExtend 64 (reconstructU32Le (BitVec.extractLsb' 32 32 v)) <<< 32#64) = v
  rw [u32_of_le_bytes, u32_of_le_bytes]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h32 : i < 32
  · simp [hi, h32]
  · simp [hi, h32, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

private def tplSeg0 : List UInt8 :=
  [0x31, 0xC0, 0x48, 0x85, 0xD2, 0x0F, 0x8E, 0xD8, 0x00, 0x00, 0x00, 0x45, 0x31, 0xC0, 0x48, 0x83,
   0xFA, 0x20, 0x0F, 0x82, 0x9D, 0x00, 0x00, 0x00, 0xB9, 0x0F, 0x00, 0x00, 0x00, 0xC5, 0xF9, 0x6E,
   0xC1, 0xC4, 0xE2, 0x7D, 0x78, 0xC0, 0x48, 0xB9]

private def tplSeg1 : List UInt8 :=
  [0xC4, 0xE1, 0xF9, 0x6E, 0xC9, 0x48, 0xB9]

private def tplSeg2 : List UInt8 :=
  [0xC4, 0xE1, 0xF9, 0x6E, 0xD1, 0xC5, 0xF1, 0x6C, 0xCA, 0xC4, 0xE3, 0x75, 0x38, 0xC9, 0x01, 0xB9]

private def tplSeg3 : List UInt8 :=
  [0xC5, 0xF9, 0x6E, 0xD1, 0xC4, 0xE3, 0x6D, 0x38, 0xD2, 0x01, 0xC5, 0xE1, 0xEF,
   0xDB, 0x48, 0x89, 0xD1, 0x48, 0x83, 0xE1, 0xE0, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xC4, 0xA1, 0x7E, 0x6F, 0x24, 0x07, 0xC5, 0xD5, 0x71, 0xD4, 0x04, 0xC5, 0xDD, 0xDB, 0xE0, 0xC4,
   0xE2, 0x75, 0x00, 0xE4, 0xC5, 0xD5, 0xDB, 0xE8, 0xC4, 0xE2, 0x6D, 0x00, 0xED, 0xC5, 0xD5, 0xDB,
   0xE4, 0xC5, 0xDD, 0x74, 0xE3, 0xC5, 0x7D, 0xD7, 0xCC, 0x41, 0xF7, 0xD1, 0xF3, 0x45, 0x0F, 0xB8,
   0xC9, 0x4C, 0x01, 0xC8, 0x49, 0x83, 0xC0, 0x20, 0x49, 0x39, 0xC8, 0x72, 0xC3, 0xC5, 0xF8, 0x77,
   0x49, 0x39, 0xD0, 0x73, 0x2E, 0x49, 0xB9]

private def tplSeg4 : List UInt8 :=
  [0x90,
   0x42, 0x0F, 0xB6, 0x0C, 0x07, 0x45, 0x31, 0xD2, 0x80, 0xF9, 0x40, 0x41, 0x0F, 0x92, 0xC2, 0x4D,
   0x89, 0xCB, 0x49, 0xD3, 0xEB, 0x45, 0x21, 0xDA, 0x4C, 0x01, 0xD0, 0x49, 0xFF, 0xC0, 0x49, 0x39,
   0xD0, 0x72, 0xDD, 0x48, 0x89, 0x06, 0xC3]

/-- Exact 231-byte standalone PIC AVX2 byte-class scanner template parameterized over
`p : Avx2NibbleLutParams` (`loTblLo64` at `0x28..0x2F`, `loTblHi64` at `0x37..0x3E`,
`hiTblU32` at `0x4F..0x52`, `scalarMask64` at `0xB7..0xBE`).
Zero `.rodata` relocations, zero stack spills, zero callee-saved register clobbers. -/
def buildAvx2NibbleLutBytes (p : Avx2NibbleLutParams) : List UInt8 :=
  [0x31, 0xC0, 0x48, 0x85, 0xD2, 0x0F, 0x8E, 0xD8, 0x00, 0x00, 0x00, 0x45, 0x31, 0xC0, 0x48, 0x83,
   0xFA, 0x20, 0x0F, 0x82, 0x9D, 0x00, 0x00, 0x00, 0xB9, 0x0F, 0x00, 0x00, 0x00, 0xC5, 0xF9, 0x6E,
   0xC1, 0xC4, 0xE2, 0x7D, 0x78, 0xC0, 0x48, 0xB9,
   byteAt64 p.loTblLo64 0, byteAt64 p.loTblLo64 1, byteAt64 p.loTblLo64 2, byteAt64 p.loTblLo64 3,
   byteAt64 p.loTblLo64 4, byteAt64 p.loTblLo64 5, byteAt64 p.loTblLo64 6, byteAt64 p.loTblLo64 7,
   0xC4, 0xE1, 0xF9, 0x6E, 0xC9, 0x48, 0xB9,
   byteAt64 p.loTblHi64 0, byteAt64 p.loTblHi64 1, byteAt64 p.loTblHi64 2, byteAt64 p.loTblHi64 3,
   byteAt64 p.loTblHi64 4, byteAt64 p.loTblHi64 5, byteAt64 p.loTblHi64 6, byteAt64 p.loTblHi64 7,
   0xC4, 0xE1, 0xF9, 0x6E, 0xD1, 0xC5, 0xF1, 0x6C, 0xCA, 0xC4, 0xE3, 0x75, 0x38, 0xC9, 0x01, 0xB9,
   byteAt32 p.hiTblU32 0, byteAt32 p.hiTblU32 1, byteAt32 p.hiTblU32 2, byteAt32 p.hiTblU32 3,
   0xC5, 0xF9, 0x6E, 0xD1, 0xC4, 0xE3, 0x6D, 0x38, 0xD2, 0x01, 0xC5, 0xE1, 0xEF,
   0xDB, 0x48, 0x89, 0xD1, 0x48, 0x83, 0xE1, 0xE0, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xC4, 0xA1, 0x7E, 0x6F, 0x24, 0x07, 0xC5, 0xD5, 0x71, 0xD4, 0x04, 0xC5, 0xDD, 0xDB, 0xE0, 0xC4,
   0xE2, 0x75, 0x00, 0xE4, 0xC5, 0xD5, 0xDB, 0xE8, 0xC4, 0xE2, 0x6D, 0x00, 0xED, 0xC5, 0xD5, 0xDB,
   0xE4, 0xC5, 0xDD, 0x74, 0xE3, 0xC5, 0x7D, 0xD7, 0xCC, 0x41, 0xF7, 0xD1, 0xF3, 0x45, 0x0F, 0xB8,
   0xC9, 0x4C, 0x01, 0xC8, 0x49, 0x83, 0xC0, 0x20, 0x49, 0x39, 0xC8, 0x72, 0xC3, 0xC5, 0xF8, 0x77,
   0x49, 0x39, 0xD0, 0x73, 0x2E, 0x49, 0xB9,
   byteAt64 p.scalarMask64 0, byteAt64 p.scalarMask64 1, byteAt64 p.scalarMask64 2, byteAt64 p.scalarMask64 3,
   byteAt64 p.scalarMask64 4, byteAt64 p.scalarMask64 5, byteAt64 p.scalarMask64 6, byteAt64 p.scalarMask64 7,
   0x90,
   0x42, 0x0F, 0xB6, 0x0C, 0x07, 0x45, 0x31, 0xD2, 0x80, 0xF9, 0x40, 0x41, 0x0F, 0x92, 0xC2, 0x4D,
   0x89, 0xCB, 0x49, 0xD3, 0xEB, 0x45, 0x21, 0xDA, 0x4C, 0x01, 0xD0, 0x49, 0xFF, 0xC0, 0x49, 0x39,
   0xD0, 0x72, 0xDD, 0x48, 0x89, 0x06, 0xC3]

set_option maxRecDepth 2000 in
private theorem buildAvx2NibbleLutBytes_eq_segs (p : Avx2NibbleLutParams) :
    buildAvx2NibbleLutBytes p =
      tplSeg0 ++
      [byteAt64 p.loTblLo64 0, byteAt64 p.loTblLo64 1, byteAt64 p.loTblLo64 2, byteAt64 p.loTblLo64 3,
       byteAt64 p.loTblLo64 4, byteAt64 p.loTblLo64 5, byteAt64 p.loTblLo64 6, byteAt64 p.loTblLo64 7] ++
      tplSeg1 ++
      [byteAt64 p.loTblHi64 0, byteAt64 p.loTblHi64 1, byteAt64 p.loTblHi64 2, byteAt64 p.loTblHi64 3,
       byteAt64 p.loTblHi64 4, byteAt64 p.loTblHi64 5, byteAt64 p.loTblHi64 6, byteAt64 p.loTblHi64 7] ++
      tplSeg2 ++
      [byteAt32 p.hiTblU32 0, byteAt32 p.hiTblU32 1, byteAt32 p.hiTblU32 2, byteAt32 p.hiTblU32 3] ++
      tplSeg3 ++
      [byteAt64 p.scalarMask64 0, byteAt64 p.scalarMask64 1, byteAt64 p.scalarMask64 2, byteAt64 p.scalarMask64 3,
       byteAt64 p.scalarMask64 4, byteAt64 p.scalarMask64 5, byteAt64 p.scalarMask64 6, byteAt64 p.scalarMask64 7] ++
      tplSeg4 := rfl

/-- Low-depth 8-byte-chunked prefix matcher (recursion depth ≤ 13 for 100 bytes; keeps pure-kernel
`decide` well below default `maxRecDepth` without needing `toArray` or `set_option maxRecDepth`!). -/
private def stripPrefixBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], bs => some bs
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: ps,
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs =>
      if p0 == b0 && p1 == b1 && p2 == b2 && p3 == b3 &&
         p4 == b4 && p5 == b5 && p6 == b6 && p7 == b7 then
        stripPrefixBytes ps bs
      else none
  | p :: ps, b :: bs =>
      if p == b then stripPrefixBytes ps bs else none
  | _ :: _, [] => none

private theorem stripPrefixBytes_sound :
    ∀ (pfx bs rest : List UInt8), stripPrefixBytes pfx bs = some rest → bs = pfx ++ rest := by
  intro pfx
  match pfx with
  | [] =>
      intro bs rest h
      simp only [stripPrefixBytes, Option.some.injEq] at h
      subst h; rfl
  | [p0] =>
      intro bs rest h
      cases bs with
      | nil => simp [stripPrefixBytes] at h
      | cons b0 bs =>
          simp only [stripPrefixBytes] at h
          split at h
          · rename_i heq
            have h0 : p0 = b0 := eq_of_beq heq
            subst h0
            simp only [Option.some.injEq] at h
            subst h; rfl
          · cases h
  | [p0, p1] | [p0, p1, p2] | [p0, p1, p2, p3] | [p0, p1, p2, p3, p4]
  | [p0, p1, p2, p3, p4, p5] | [p0, p1, p2, p3, p4, p5, p6] =>
      intro bs rest h
      cases bs with
      | nil => simp [stripPrefixBytes] at h
      | cons b0 bs =>
          simp only [stripPrefixBytes] at h
          split at h
          · rename_i heq
            have h0 : p0 = b0 := eq_of_beq heq
            subst h0
            have ih := stripPrefixBytes_sound _ bs rest h
            simp [ih]
          · cases h
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 :: ps =>
      intro bs rest h
      match bs with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs' =>
          simp only [stripPrefixBytes] at h
          split at h
          · rename_i heq
            simp only [Bool.and_eq_true, beq_iff_eq] at heq
            rcases heq with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            have ih := stripPrefixBytes_sound ps bs' rest h
            simp [ih]
          · cases h
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
      | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
          simp [stripPrefixBytes] at h

private def takeU32Le : List UInt8 → Option (BitVec 32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let v : BitVec 32 :=
        BitVec.zeroExtend 32 b0.toBitVec |||
        (BitVec.zeroExtend 32 b1.toBitVec <<< 8#32) |||
        (BitVec.zeroExtend 32 b2.toBitVec <<< 16#32) |||
        (BitVec.zeroExtend 32 b3.toBitVec <<< 24#32)
      some (v, rest)
  | _ => none

private def takeU64Le : List UInt8 → Option (BitVec 64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let lo : BitVec 32 :=
        BitVec.zeroExtend 32 b0.toBitVec |||
        (BitVec.zeroExtend 32 b1.toBitVec <<< 8#32) |||
        (BitVec.zeroExtend 32 b2.toBitVec <<< 16#32) |||
        (BitVec.zeroExtend 32 b3.toBitVec <<< 24#32)
      let hi : BitVec 32 :=
        BitVec.zeroExtend 32 b4.toBitVec |||
        (BitVec.zeroExtend 32 b5.toBitVec <<< 8#32) |||
        (BitVec.zeroExtend 32 b6.toBitVec <<< 16#32) |||
        (BitVec.zeroExtend 32 b7.toBitVec <<< 24#32)
      some (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32#64), rest)
  | _ => none

private theorem byteAt32_of_u32_bytes (b0 b1 b2 b3 : UInt8) :
    let v : BitVec 32 :=
      BitVec.zeroExtend 32 b0.toBitVec |||
      (BitVec.zeroExtend 32 b1.toBitVec <<< 8#32) |||
      (BitVec.zeroExtend 32 b2.toBitVec <<< 16#32) |||
      (BitVec.zeroExtend 32 b3.toBitVec <<< 24#32)
    byteAt32 v 0 = b0 ∧ byteAt32 v 1 = b1 ∧ byteAt32 v 2 = b2 ∧ byteAt32 v 3 = b3 := by
  intro v
  have mkEq : ∀ (x y : UInt8), x.toBitVec = y.toBitVec → x = y := fun x y h => by
    have := congrArg UInt8.ofBitVec h; simpa using this
  refine ⟨mkEq _ _ ?_, mkEq _ _ ?_, mkEq _ _ ?_, mkEq _ _ ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [v, byteAt32, hi, show i < 32 by omega, show i < 16 by omega, show i < 24 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [v, byteAt32, hi, show 8 + i < 32 by omega, show ¬ (8 + i < 8) by omega,
      show 8 + i < 16 by omega, show 8 + i < 24 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [v, byteAt32, hi, show 16 + i < 32 by omega, show ¬ (16 + i < 8) by omega,
      show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega,
      BitVec.getLsbD_of_ge b0.toBitVec (16 + i) (by omega),
      BitVec.getLsbD_of_ge b1.toBitVec (16 + i - 8) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [v, byteAt32, hi, show 24 + i < 32 by omega, show ¬ (24 + i < 8) by omega,
      show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega,
      BitVec.getLsbD_of_ge b0.toBitVec (24 + i) (by omega),
      BitVec.getLsbD_of_ge b1.toBitVec (24 + i - 8) (by omega),
      BitVec.getLsbD_of_ge b2.toBitVec (24 + i - 16) (by omega)]

private theorem takeU32Le_sound {bs rest : List UInt8} {v : BitVec 32}
    (h : takeU32Le bs = some (v, rest)) :
    bs = [byteAt32 v 0, byteAt32 v 1, byteAt32 v 2, byteAt32 v 3] ++ rest := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: bs' =>
      simp only [takeU32Le, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases byteAt32_of_u32_bytes b0 b1 b2 b3 with ⟨h0, h1, h2, h3⟩
      rw [h0, h1, h2, h3]; rfl
  | [] | [_] | [_, _] | [_, _, _] => simp [takeU32Le] at h

private theorem takeU64Le_sound {bs rest : List UInt8} {v : BitVec 64}
    (h : takeU64Le bs = some (v, rest)) :
    bs = [byteAt64 v 0, byteAt64 v 1, byteAt64 v 2, byteAt64 v 3,
          byteAt64 v 4, byteAt64 v 5, byteAt64 v 6, byteAt64 v 7] ++ rest := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs' =>
      simp only [takeU64Le, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      let lo : BitVec 32 :=
        BitVec.zeroExtend 32 b0.toBitVec |||
        (BitVec.zeroExtend 32 b1.toBitVec <<< 8#32) |||
        (BitVec.zeroExtend 32 b2.toBitVec <<< 16#32) |||
        (BitVec.zeroExtend 32 b3.toBitVec <<< 24#32)
      let hi : BitVec 32 :=
        BitVec.zeroExtend 32 b4.toBitVec |||
        (BitVec.zeroExtend 32 b5.toBitVec <<< 8#32) |||
        (BitVec.zeroExtend 32 b6.toBitVec <<< 16#32) |||
        (BitVec.zeroExtend 32 b7.toBitVec <<< 24#32)
      have hlo_ext : BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32#64)) = lo := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi32
        simp [hi32, show i < 64 by omega]
      have hhi_ext : BitVec.extractLsb' 32 32 (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32#64)) = hi := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi32
        simp [hi32, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega]
      rw [byteAt64_lo _ 0 (by omega), byteAt64_lo _ 1 (by omega),
          byteAt64_lo _ 2 (by omega), byteAt64_lo _ 3 (by omega),
          byteAt64_hi _ 0 (by omega), byteAt64_hi _ 1 (by omega),
          byteAt64_hi _ 2 (by omega), byteAt64_hi _ 3 (by omega)]
      rw [hlo_ext, hhi_ext]
      rcases byteAt32_of_u32_bytes b0 b1 b2 b3 with ⟨h0, h1, h2, h3⟩
      rcases byteAt32_of_u32_bytes b4 b5 b6 b7 with ⟨h4, h5, h6, h7⟩
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp [takeU64Le] at h

/-- Decidable fail-closed structural validator & parameter extractor for the 231-byte
standalone PIC AVX2 nibble-LUT byte-class scanner template.
Checks EVERY single one of the 231 bytes in a single low-depth pass (recursion depth ≤ 13);
if even 1 bit deviates outside the 4 LUT/mask immediates (e.g. an added `cmp rdx, 5; jae ...`
backdoor, wrong opcode, wrong register, or wrong length), returns `none` immediately! -/
def extractAvx2NibbleLutParams (bytes : List UInt8) : Option Avx2NibbleLutParams :=
  match stripPrefixBytes tplSeg0 bytes with
  | none => none
  | some r0 =>
    match takeU64Le r0 with
    | none => none
    | some (lo0, r1) =>
      match stripPrefixBytes tplSeg1 r1 with
      | none => none
      | some r2 =>
        match takeU64Le r2 with
        | none => none
        | some (lo1, r3) =>
          match stripPrefixBytes tplSeg2 r3 with
          | none => none
          | some r4 =>
            match takeU32Le r4 with
            | none => none
            | some (hi, r5) =>
              match stripPrefixBytes tplSeg3 r5 with
              | none => none
              | some r6 =>
                match takeU64Le r6 with
                | none => none
                | some (sm, r7) =>
                  match stripPrefixBytes tplSeg4 r7 with
                  | some [] => some { loTblLo64 := lo0, loTblHi64 := lo1, hiTblU32 := hi, scalarMask64 := sm }
                  | _ => none

theorem extractAvx2NibbleLutParams_sound {bytes : List UInt8} {p : Avx2NibbleLutParams}
    (h : extractAvx2NibbleLutParams bytes = some p) :
    bytes = buildAvx2NibbleLutBytes p := by
  unfold extractAvx2NibbleLutParams at h
  cases h0 : stripPrefixBytes tplSeg0 bytes with
  | none => rw [h0] at h; cases h
  | some r0 =>
    rw [h0] at h; dsimp only at h
    cases h1 : takeU64Le r0 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨lo0, r1⟩; rw [h1] at h; dsimp only at h
      cases h2 : stripPrefixBytes tplSeg1 r1 with
      | none => rw [h2] at h; cases h
      | some r2 =>
        rw [h2] at h; dsimp only at h
        cases h3 : takeU64Le r2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨lo1, r3⟩; rw [h3] at h; dsimp only at h
          cases h4 : stripPrefixBytes tplSeg2 r3 with
          | none => rw [h4] at h; cases h
          | some r4 =>
            rw [h4] at h; dsimp only at h
            cases h5 : takeU32Le r4 with
            | none => rw [h5] at h; cases h
            | some p5 =>
              rcases p5 with ⟨hi, r5⟩; rw [h5] at h; dsimp only at h
              cases h6 : stripPrefixBytes tplSeg3 r5 with
              | none => rw [h6] at h; cases h
              | some r6 =>
                rw [h6] at h; dsimp only at h
                cases h7 : takeU64Le r6 with
                | none => rw [h7] at h; cases h
                | some p7 =>
                  rcases p7 with ⟨sm, r7⟩; rw [h7] at h; dsimp only at h
                  cases h8 : stripPrefixBytes tplSeg4 r7 with
                  | none => rw [h8] at h; cases h
                  | some r8 =>
                    cases r8 with
                    | cons _ _ => rw [h8] at h; cases h
                    | nil =>
                      rw [h8] at h; dsimp only at h
                      injection h with hp; subst hp
                      have e0 := stripPrefixBytes_sound _ _ _ h0
                      have e1 := takeU64Le_sound h1
                      have e2 := stripPrefixBytes_sound _ _ _ h2
                      have e3 := takeU64Le_sound h3
                      have e4 := stripPrefixBytes_sound _ _ _ h4
                      have e5 := takeU32Le_sound h5
                      have e6 := stripPrefixBytes_sound _ _ _ h6
                      have e7 := takeU64Le_sound h7
                      have e8 := stripPrefixBytes_sound _ _ _ h8
                      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, buildAvx2NibbleLutBytes_eq_segs]
                      simp [List.append_assoc]

/-- Parameterized 55-instruction decoded program of `buildAvx2NibbleLutBytes p`. -/
def avx2NibbleLutProgDecoded (p : Avx2NibbleLutParams) : List DecodedAvx2Instr := [
  ⟨0x00, 0x02, .xor32RR .rax .rax⟩,
  ⟨0x02, 0x05, .test64RR .rdx .rdx⟩,
  ⟨0x05, 0x0B, .jcc .le 0xE3⟩,
  ⟨0x0B, 0x0E, .xor32RR .r8 .r8⟩,
  ⟨0x0E, 0x12, .cmp64RI .rdx 0x20#64⟩,
  ⟨0x12, 0x18, .jcc .b 0xB5⟩,
  ⟨0x18, 0x1D, .mov32RI .rcx 0x0F#32⟩,
  ⟨0x1D, 0x21, .vmovdFromR32 .ymm0 .rcx⟩,
  ⟨0x21, 0x26, .vpbroadcastb true .ymm0 (.reg .ymm0)⟩,
  ⟨0x26, 0x30, .mov64RI .rcx p.loTblLo64⟩,
  ⟨0x30, 0x35, .vmovqFromR64 .ymm1 .rcx⟩,
  ⟨0x35, 0x3F, .mov64RI .rcx p.loTblHi64⟩,
  ⟨0x3F, 0x44, .vmovqFromR64 .ymm2 .rcx⟩,
  ⟨0x44, 0x48, .vpunpcklqdq false .ymm1 .ymm1 (.reg .ymm2)⟩,
  ⟨0x48, 0x4E, .vinserti128 .ymm1 .ymm1 (.reg .ymm1) 1#8⟩,
  ⟨0x4E, 0x53, .mov32RI .rcx p.hiTblU32⟩,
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
  ⟨0xB5, 0xBF, .mov64RI .r9 p.scalarMask64⟩,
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

private theorem decodeAvx2ProgramAux_step {bs : Array UInt8} {fuel pc : Nat}
    {di : DecodedAvx2Instr} {rest : List DecodedAvx2Instr}
    (hlt : pc < bs.size)
    (hdec : decodeAvx2InstrAtArr bs pc = some di)
    (hadv : pc < di.nextPc)
    (hrest : decodeAvx2ProgramAux bs fuel di.nextPc = some rest) :
    decodeAvx2ProgramAux bs (fuel + 1) pc = some (di :: rest) := by
  unfold decodeAvx2ProgramAux
  have hne : (pc == bs.size) = false := beq_false_of_ne (by omega)
  have hngt : ¬ (pc > bs.size) := by omega
  have hnle : ¬ (di.nextPc ≤ pc) := by omega
  simp only [hne, hngt, hdec, hnle, hrest, Bool.false_eq_true, ↓reduceIte]

private theorem decodeAvx2ProgramAux_done {bs : Array UInt8} {fuel : Nat} :
    decodeAvx2ProgramAux bs (fuel + 1) bs.size = some [] := by
  unfold decodeAvx2ProgramAux; simp

set_option maxRecDepth 4000 in
private theorem decode_tpl_26 (p : Avx2NibbleLutParams) :
    decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray 0x26 =
      some ⟨0x26, 0x30, .mov64RI .rcx p.loTblLo64⟩ := by
  have h : decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray 0x26 =
      some ⟨0x26, 0x30, .mov64RI .rcx (reconstructU64Le p.loTblLo64)⟩ := by
    simp [decodeAvx2InstrAtArr, getByteAt, readU64At, readU32At, buildAvx2NibbleLutBytes,
      reconstructU64Le, regOfIdx]
  rw [u64_of_le_bytes] at h; exact h

set_option maxRecDepth 4000 in
private theorem decode_tpl_35 (p : Avx2NibbleLutParams) :
    decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray 0x35 =
      some ⟨0x35, 0x3F, .mov64RI .rcx p.loTblHi64⟩ := by
  have h : decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray 0x35 =
      some ⟨0x35, 0x3F, .mov64RI .rcx (reconstructU64Le p.loTblHi64)⟩ := by
    simp [decodeAvx2InstrAtArr, getByteAt, readU64At, readU32At, buildAvx2NibbleLutBytes,
      reconstructU64Le, regOfIdx]
  rw [u64_of_le_bytes] at h; exact h

set_option maxRecDepth 4000 in
private theorem decode_tpl_4E (p : Avx2NibbleLutParams) :
    decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray 0x4E =
      some ⟨0x4E, 0x53, .mov32RI .rcx p.hiTblU32⟩ := by
  have h : decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray 0x4E =
      some ⟨0x4E, 0x53, .mov32RI .rcx (reconstructU32Le p.hiTblU32)⟩ := by
    simp [decodeAvx2InstrAtArr, getByteAt, readU32At, buildAvx2NibbleLutBytes,
      reconstructU32Le, regOfIdx]
  rw [u32_of_le_bytes] at h; exact h

set_option maxRecDepth 4000 in
private theorem decode_tpl_B5 (p : Avx2NibbleLutParams) :
    decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray 0xB5 =
      some ⟨0xB5, 0xBF, .mov64RI .r9 p.scalarMask64⟩ := by
  have h : decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray 0xB5 =
      some ⟨0xB5, 0xBF, .mov64RI .r9 (reconstructU64Le p.scalarMask64)⟩ := by
    simp [decodeAvx2InstrAtArr, getByteAt, readU64At, readU32At, buildAvx2NibbleLutBytes,
      reconstructU64Le, regOfIdx]
  rw [u64_of_le_bytes] at h; exact h

private def isFixedTplIdx (i : Nat) : Bool :=
  (i < 40) || (48 ≤ i && i < 55) || (63 ≤ i && i < 79) || (83 ≤ i && i < 183) || (191 ≤ i && i < 231)

private def tplFixedByte (i : Nat) : Option UInt8 :=
  if i < 40 then tplSeg0[i]?
  else if 48 ≤ i && i < 55 then tplSeg1[i - 48]?
  else if 63 ≤ i && i < 79 then tplSeg2[i - 63]?
  else if 83 ≤ i && i < 183 then tplSeg3[i - 83]?
  else if 191 ≤ i && i < 231 then tplSeg4[i - 191]?
  else none

private theorem getByteAt_tpl_fixed (p : Avx2NibbleLutParams) (i : Nat)
    (hi : isFixedTplIdx i = true) :
    getByteAt (buildAvx2NibbleLutBytes p).toArray i = tplFixedByte i := by
  unfold getByteAt
  rw [List.getElem?_toArray, buildAvx2NibbleLutBytes_eq_segs]
  have hlen0 : tplSeg0.length = 40 := rfl
  have hlen1 : tplSeg1.length = 7 := rfl
  have hlen2 : tplSeg2.length = 16 := rfl
  have hlen3 : tplSeg3.length = 100 := rfl
  have hlenU64 : ∀ v : BitVec 64,
      [byteAt64 v 0, byteAt64 v 1, byteAt64 v 2, byteAt64 v 3,
       byteAt64 v 4, byteAt64 v 5, byteAt64 v 6, byteAt64 v 7].length = 8 := fun _ => rfl
  have hlenU32 : ∀ v : BitVec 32,
      [byteAt32 v 0, byteAt32 v 1, byteAt32 v 2, byteAt32 v 3].length = 4 := fun _ => rfl
  simp only [List.append_assoc]
  unfold isFixedTplIdx at hi
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  unfold tplFixedByte
  rcases hi with (((h0 | ⟨h1a, h1b⟩) | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩) | ⟨h4a, h4b⟩
  · rw [List.getElem?_append_left (by omega)]
    simp [h0]
  · rw [List.getElem?_append_right (by omega), hlen0,
        List.getElem?_append_right (by rw [hlenU64]; omega), hlenU64,
        List.getElem?_append_left (by omega)]
    have hidx : i - 40 - 8 = i - 48 := by omega
    rw [hidx]
    simp only [show ¬ (i < 40) by omega, h1a, h1b, decide_true, Bool.and_self, ↓reduceIte]
  · rw [List.getElem?_append_right (by omega), hlen0,
        List.getElem?_append_right (by rw [hlenU64]; omega), hlenU64,
        List.getElem?_append_right (by omega), hlen1,
        List.getElem?_append_right (by rw [hlenU64]; omega), hlenU64,
        List.getElem?_append_left (by omega)]
    have hidx : i - 40 - 8 - 7 - 8 = i - 63 := by omega
    rw [hidx]
    simp only [show ¬ (i < 40) by omega, show ¬ (i < 55) by omega, h2a, h2b,
      decide_true, decide_false, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  · rw [List.getElem?_append_right (by omega), hlen0,
        List.getElem?_append_right (by rw [hlenU64]; omega), hlenU64,
        List.getElem?_append_right (by omega), hlen1,
        List.getElem?_append_right (by rw [hlenU64]; omega), hlenU64,
        List.getElem?_append_right (by omega), hlen2,
        List.getElem?_append_right (by rw [hlenU32]; omega), hlenU32,
        List.getElem?_append_left (by omega)]
    have hidx : i - 40 - 8 - 7 - 8 - 16 - 4 = i - 83 := by omega
    rw [hidx]
    simp only [show ¬ (i < 40) by omega, show ¬ (i < 55) by omega, show ¬ (i < 79) by omega,
      h3a, h3b, decide_true, decide_false, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  · rw [List.getElem?_append_right (by omega), hlen0,
        List.getElem?_append_right (by rw [hlenU64]; omega), hlenU64,
        List.getElem?_append_right (by omega), hlen1,
        List.getElem?_append_right (by rw [hlenU64]; omega), hlenU64,
        List.getElem?_append_right (by omega), hlen2,
        List.getElem?_append_right (by rw [hlenU32]; omega), hlenU32,
        List.getElem?_append_right (by omega), hlen3,
        List.getElem?_append_right (by rw [hlenU64]; omega), hlenU64]
    have hidx : i - 40 - 8 - 7 - 8 - 16 - 4 - 100 - 8 = i - 191 := by omega
    rw [hidx]
    simp only [show ¬ (i < 40) by omega, show ¬ (i < 55) by omega, show ¬ (i < 79) by omega,
      show ¬ (i < 183) by omega, h4a, h4b, decide_true, decide_false, Bool.and_false,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem getByteAt_tpl_val (p : Avx2NibbleLutParams) (i : Nat) (b : UInt8)
    (h : tplFixedByte i = some b) :
    getByteAt (buildAvx2NibbleLutBytes p).toArray i = some b := by
  have hi : isFixedTplIdx i = true := by
    unfold tplFixedByte at h; unfold isFixedTplIdx
    by_cases h0 : i < 40; · simp [h0]
    by_cases h1 : (48 ≤ i && i < 55) = true; · simp [h1]
    by_cases h2 : (63 ≤ i && i < 79) = true; · simp [h2]
    by_cases h3 : (83 ≤ i && i < 183) = true; · simp [h3]
    by_cases h4 : (191 ≤ i && i < 231) = true; · simp [h4]
    simp [h0, h1, h2, h3, h4] at h
  rw [getByteAt_tpl_fixed p i hi, h]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
/-- Universal symbolic decode soundness: for ANY `p : Avx2NibbleLutParams`,
`decodeAvx2Program (buildAvx2NibbleLutBytes p)` ALWAYS decodes to `some (avx2NibbleLutProgDecoded p)`
(100% pure Lean kernel, ZERO `bv_decide` axioms)! -/
theorem decodeAvx2Program_buildAvx2NibbleLutBytes (p : Avx2NibbleLutParams) :
    decodeAvx2Program (buildAvx2NibbleLutBytes p) = some (avx2NibbleLutProgDecoded p) := by
  unfold decodeAvx2Program
  dsimp only
  have hsz : (buildAvx2NibbleLutBytes p).toArray.size = 231 := rfl
  have hstep : ∀ {fuel pc nextPc : Nat} {ins : Avx2Instr} {rest : List DecodedAvx2Instr},
      pc < 231 →
      decodeAvx2InstrAtArr (buildAvx2NibbleLutBytes p).toArray pc = some ⟨pc, nextPc, ins⟩ →
      pc < nextPc →
      decodeAvx2ProgramAux (buildAvx2NibbleLutBytes p).toArray fuel nextPc = some rest →
      decodeAvx2ProgramAux (buildAvx2NibbleLutBytes p).toArray (fuel + 1) pc = some (⟨pc, nextPc, ins⟩ :: rest) :=
    fun hlt hdec hadv hrest => decodeAvx2ProgramAux_step (by rw [hsz]; exact hlt) hdec hadv hrest
  rw [hsz]
  unfold avx2NibbleLutProgDecoded
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 0 0x31 rfl; have hb1 := getByteAt_tpl_val p 1 0xC0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 2 0x48 rfl; have hb1 := getByteAt_tpl_val p 3 0x85 rfl; have hb2 := getByteAt_tpl_val p 4 0xD2 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 5 0x0F rfl; have hb1 := getByteAt_tpl_val p 6 0x8E rfl; have hb2 := getByteAt_tpl_val p 7 0xD8 rfl; have hb3 := getByteAt_tpl_val p 8 0x00 rfl; have hb4 := getByteAt_tpl_val p 9 0x00 rfl; have hb5 := getByteAt_tpl_val p 10 0x00 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4, hb5]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4, hb5]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 11 0x45 rfl; have hb1 := getByteAt_tpl_val p 12 0x31 rfl; have hb2 := getByteAt_tpl_val p 13 0xC0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 14 0x48 rfl; have hb1 := getByteAt_tpl_val p 15 0x83 rfl; have hb2 := getByteAt_tpl_val p 16 0xFA rfl; have hb3 := getByteAt_tpl_val p 17 0x20 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 18 0x0F rfl; have hb1 := getByteAt_tpl_val p 19 0x82 rfl; have hb2 := getByteAt_tpl_val p 20 0x9D rfl; have hb3 := getByteAt_tpl_val p 21 0x00 rfl; have hb4 := getByteAt_tpl_val p 22 0x00 rfl; have hb5 := getByteAt_tpl_val p 23 0x00 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4, hb5]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4, hb5]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 24 0xB9 rfl; have hb1 := getByteAt_tpl_val p 25 0x0F rfl; have hb2 := getByteAt_tpl_val p 26 0x00 rfl; have hb3 := getByteAt_tpl_val p 27 0x00 rfl; have hb4 := getByteAt_tpl_val p 28 0x00 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 29 0xC5 rfl; have hb1 := getByteAt_tpl_val p 30 0xF9 rfl; have hb2 := getByteAt_tpl_val p 31 0x6E rfl; have hb3 := getByteAt_tpl_val p 32 0xC1 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 33 0xC4 rfl; have hb1 := getByteAt_tpl_val p 34 0xE2 rfl; have hb2 := getByteAt_tpl_val p 35 0x7D rfl; have hb3 := getByteAt_tpl_val p 36 0x78 rfl; have hb4 := getByteAt_tpl_val p 37 0xC0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (decode_tpl_26 p) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 48 0xC4 rfl; have hb1 := getByteAt_tpl_val p 49 0xE1 rfl; have hb2 := getByteAt_tpl_val p 50 0xF9 rfl; have hb3 := getByteAt_tpl_val p 51 0x6E rfl; have hb4 := getByteAt_tpl_val p 52 0xC9 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (decode_tpl_35 p) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 63 0xC4 rfl; have hb1 := getByteAt_tpl_val p 64 0xE1 rfl; have hb2 := getByteAt_tpl_val p 65 0xF9 rfl; have hb3 := getByteAt_tpl_val p 66 0x6E rfl; have hb4 := getByteAt_tpl_val p 67 0xD1 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 68 0xC5 rfl; have hb1 := getByteAt_tpl_val p 69 0xF1 rfl; have hb2 := getByteAt_tpl_val p 70 0x6C rfl; have hb3 := getByteAt_tpl_val p 71 0xCA rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 72 0xC4 rfl; have hb1 := getByteAt_tpl_val p 73 0xE3 rfl; have hb2 := getByteAt_tpl_val p 74 0x75 rfl; have hb3 := getByteAt_tpl_val p 75 0x38 rfl; have hb4 := getByteAt_tpl_val p 76 0xC9 rfl; have hb5 := getByteAt_tpl_val p 77 0x01 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4, hb5]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4, hb5]) (by decide) ?_
  refine hstep (by decide) (decode_tpl_4E p) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 83 0xC5 rfl; have hb1 := getByteAt_tpl_val p 84 0xF9 rfl; have hb2 := getByteAt_tpl_val p 85 0x6E rfl; have hb3 := getByteAt_tpl_val p 86 0xD1 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 87 0xC4 rfl; have hb1 := getByteAt_tpl_val p 88 0xE3 rfl; have hb2 := getByteAt_tpl_val p 89 0x6D rfl; have hb3 := getByteAt_tpl_val p 90 0x38 rfl; have hb4 := getByteAt_tpl_val p 91 0xD2 rfl; have hb5 := getByteAt_tpl_val p 92 0x01 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4, hb5]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4, hb5]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 93 0xC5 rfl; have hb1 := getByteAt_tpl_val p 94 0xE1 rfl; have hb2 := getByteAt_tpl_val p 95 0xEF rfl; have hb3 := getByteAt_tpl_val p 96 0xDB rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 97 0x48 rfl; have hb1 := getByteAt_tpl_val p 98 0x89 rfl; have hb2 := getByteAt_tpl_val p 99 0xD1 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 100 0x48 rfl; have hb1 := getByteAt_tpl_val p 101 0x83 rfl; have hb2 := getByteAt_tpl_val p 102 0xE1 rfl; have hb3 := getByteAt_tpl_val p 103 0xE0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 104 0x0F rfl; have hb1 := getByteAt_tpl_val p 105 0x1F rfl; have hb2 := getByteAt_tpl_val p 106 0x84 rfl; have hb3 := getByteAt_tpl_val p 107 0x00 rfl; have hb4 := getByteAt_tpl_val p 108 0x00 rfl; have hb5 := getByteAt_tpl_val p 109 0x00 rfl; have hb6 := getByteAt_tpl_val p 110 0x00 rfl; have hb7 := getByteAt_tpl_val p 111 0x00 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 112 0xC4 rfl; have hb1 := getByteAt_tpl_val p 113 0xA1 rfl; have hb2 := getByteAt_tpl_val p 114 0x7E rfl; have hb3 := getByteAt_tpl_val p 115 0x6F rfl; have hb4 := getByteAt_tpl_val p 116 0x24 rfl; have hb5 := getByteAt_tpl_val p 117 0x07 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4, hb5]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4, hb5]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 118 0xC5 rfl; have hb1 := getByteAt_tpl_val p 119 0xD5 rfl; have hb2 := getByteAt_tpl_val p 120 0x71 rfl; have hb3 := getByteAt_tpl_val p 121 0xD4 rfl; have hb4 := getByteAt_tpl_val p 122 0x04 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 123 0xC5 rfl; have hb1 := getByteAt_tpl_val p 124 0xDD rfl; have hb2 := getByteAt_tpl_val p 125 0xDB rfl; have hb3 := getByteAt_tpl_val p 126 0xE0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 127 0xC4 rfl; have hb1 := getByteAt_tpl_val p 128 0xE2 rfl; have hb2 := getByteAt_tpl_val p 129 0x75 rfl; have hb3 := getByteAt_tpl_val p 130 0x00 rfl; have hb4 := getByteAt_tpl_val p 131 0xE4 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 132 0xC5 rfl; have hb1 := getByteAt_tpl_val p 133 0xD5 rfl; have hb2 := getByteAt_tpl_val p 134 0xDB rfl; have hb3 := getByteAt_tpl_val p 135 0xE8 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 136 0xC4 rfl; have hb1 := getByteAt_tpl_val p 137 0xE2 rfl; have hb2 := getByteAt_tpl_val p 138 0x6D rfl; have hb3 := getByteAt_tpl_val p 139 0x00 rfl; have hb4 := getByteAt_tpl_val p 140 0xED rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 141 0xC5 rfl; have hb1 := getByteAt_tpl_val p 142 0xD5 rfl; have hb2 := getByteAt_tpl_val p 143 0xDB rfl; have hb3 := getByteAt_tpl_val p 144 0xE4 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 145 0xC5 rfl; have hb1 := getByteAt_tpl_val p 146 0xDD rfl; have hb2 := getByteAt_tpl_val p 147 0x74 rfl; have hb3 := getByteAt_tpl_val p 148 0xE3 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 149 0xC5 rfl; have hb1 := getByteAt_tpl_val p 150 0x7D rfl; have hb2 := getByteAt_tpl_val p 151 0xD7 rfl; have hb3 := getByteAt_tpl_val p 152 0xCC rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 153 0x41 rfl; have hb1 := getByteAt_tpl_val p 154 0xF7 rfl; have hb2 := getByteAt_tpl_val p 155 0xD1 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 156 0xF3 rfl; have hb1 := getByteAt_tpl_val p 157 0x45 rfl; have hb2 := getByteAt_tpl_val p 158 0x0F rfl; have hb3 := getByteAt_tpl_val p 159 0xB8 rfl; have hb4 := getByteAt_tpl_val p 160 0xC9 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 161 0x4C rfl; have hb1 := getByteAt_tpl_val p 162 0x01 rfl; have hb2 := getByteAt_tpl_val p 163 0xC8 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 164 0x49 rfl; have hb1 := getByteAt_tpl_val p 165 0x83 rfl; have hb2 := getByteAt_tpl_val p 166 0xC0 rfl; have hb3 := getByteAt_tpl_val p 167 0x20 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 168 0x49 rfl; have hb1 := getByteAt_tpl_val p 169 0x39 rfl; have hb2 := getByteAt_tpl_val p 170 0xC8 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 171 0x72 rfl; have hb1 := getByteAt_tpl_val p 172 0xC3 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 173 0xC5 rfl; have hb1 := getByteAt_tpl_val p 174 0xF8 rfl; have hb2 := getByteAt_tpl_val p 175 0x77 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 176 0x49 rfl; have hb1 := getByteAt_tpl_val p 177 0x39 rfl; have hb2 := getByteAt_tpl_val p 178 0xD0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 179 0x73 rfl; have hb1 := getByteAt_tpl_val p 180 0x2E rfl; simp [decodeAvx2InstrAtArr, hb0, hb1]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1]) (by decide) ?_
  refine hstep (by decide) (decode_tpl_B5 p) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 191 0x90 rfl; simp [decodeAvx2InstrAtArr, hb0]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 192 0x42 rfl; have hb1 := getByteAt_tpl_val p 193 0x0F rfl; have hb2 := getByteAt_tpl_val p 194 0xB6 rfl; have hb3 := getByteAt_tpl_val p 195 0x0C rfl; have hb4 := getByteAt_tpl_val p 196 0x07 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3, hb4]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3, hb4]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 197 0x45 rfl; have hb1 := getByteAt_tpl_val p 198 0x31 rfl; have hb2 := getByteAt_tpl_val p 199 0xD2 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 200 0x80 rfl; have hb1 := getByteAt_tpl_val p 201 0xF9 rfl; have hb2 := getByteAt_tpl_val p 202 0x40 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 203 0x41 rfl; have hb1 := getByteAt_tpl_val p 204 0x0F rfl; have hb2 := getByteAt_tpl_val p 205 0x92 rfl; have hb3 := getByteAt_tpl_val p 206 0xC2 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2, hb3]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2, hb3]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 207 0x4D rfl; have hb1 := getByteAt_tpl_val p 208 0x89 rfl; have hb2 := getByteAt_tpl_val p 209 0xCB rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 210 0x49 rfl; have hb1 := getByteAt_tpl_val p 211 0xD3 rfl; have hb2 := getByteAt_tpl_val p 212 0xEB rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 213 0x45 rfl; have hb1 := getByteAt_tpl_val p 214 0x21 rfl; have hb2 := getByteAt_tpl_val p 215 0xDA rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 216 0x4C rfl; have hb1 := getByteAt_tpl_val p 217 0x01 rfl; have hb2 := getByteAt_tpl_val p 218 0xD0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 219 0x49 rfl; have hb1 := getByteAt_tpl_val p 220 0xFF rfl; have hb2 := getByteAt_tpl_val p 221 0xC0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 222 0x49 rfl; have hb1 := getByteAt_tpl_val p 223 0x39 rfl; have hb2 := getByteAt_tpl_val p 224 0xD0 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 225 0x72 rfl; have hb1 := getByteAt_tpl_val p 226 0xDD rfl; simp [decodeAvx2InstrAtArr, hb0, hb1]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 227 0x48 rfl; have hb1 := getByteAt_tpl_val p 228 0x89 rfl; have hb2 := getByteAt_tpl_val p 229 0x06 rfl; simp [decodeAvx2InstrAtArr, hb0, hb1, hb2]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0, hb1, hb2]) (by decide) ?_
  refine hstep (by decide) (by have hb0 := getByteAt_tpl_val p 230 0xC3 rfl; simp [decodeAvx2InstrAtArr, hb0]; try simp [decodeVexBody, decodeModRM, readS8At, readU8At, readU32At, readS32At, regOfIdx, YmmReg.fromNat, addRelTarget, condCodeOfNibble, hb0]) (by decide) ?_
  simpa [hsz] using (decodeAvx2ProgramAux_done (bs := (buildAvx2NibbleLutBytes p).toArray) (fuel := 176))

/-! ## 6. Parameterized 32-Byte AVX2 Nibble-LUT & Scalar-Tail Mathematical Semantics -/

/-- Generic count of bytes satisfying predicate `pred` in `[base + start, base + start + len)` (mod 2^64). -/
def countPredRange (pred : BitVec 8 → Bool) (mem : Mem) (base : BitVec 64) (start : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 =>
      countPredRange pred mem base start k +
        (if pred (readU8Bv mem (base + BitVec.ofNat 64 (start + k))) then 1#64 else 0#64)

theorem countPredRange_add (pred : BitVec 8 → Bool) (mem : Mem) (base : BitVec 64) (s a b : Nat) :
    countPredRange pred mem base s (a + b) =
      countPredRange pred mem base s a + countPredRange pred mem base (s + a) b := by
  induction b with
  | zero => simp [countPredRange]
  | succ k ih =>
      rw [Nat.add_succ]
      simp only [countPredRange, ih, Nat.add_assoc]
      rw [BitVec.add_assoc]

theorem countPredRange_congr {p1 p2 : BitVec 8 → Bool} (h : ∀ b, p1 b = p2 b)
    (mem : Mem) (base : BitVec 64) (start len : Nat) :
    countPredRange p1 mem base start len = countPredRange p2 mem base start len := by
  induction len with
  | zero => rfl
  | succ k ih => simp only [countPredRange, ih, h]

/-- Parameterized 256-bit constant registers constructed by `buildAvx2NibbleLutBytes p`'s prologue. -/
def respMask0fVec : Ymm := avx2BroadcastB 0x0F#8 true
def loLut128 (p : Avx2NibbleLutParams) : Ymm :=
  avx2Punpcklqdq (avx2Vmovq p.loTblLo64) (avx2Vmovq p.loTblHi64) false
def loLutVec (p : Avx2NibbleLutParams) : Ymm :=
  avx2Inserti128 (loLut128 p) (loLut128 p) 1#8
def hiLut128 (p : Avx2NibbleLutParams) : Ymm :=
  avx2Vmovd p.hiTblU32
def hiLutVec (p : Avx2NibbleLutParams) : Ymm :=
  avx2Inserti128 (hiLut128 p) (hiLut128 p) 1#8

/-- Parameterized single-byte LUT lookup for low nibble `lo ∈ 0..15`. -/
@[simp] def lutLoByte (p : Avx2NibbleLutParams) (lo : Nat) : BitVec 8 :=
  if lo < 8 then BitVec.extractLsb' (8 * lo) 8 p.loTblLo64
  else if lo < 16 then BitVec.extractLsb' (8 * (lo - 8)) 8 p.loTblHi64
  else 0#8

/-- Parameterized single-byte LUT lookup for high nibble `hi ∈ 0..15`. -/
@[simp] def lutHiByte (p : Avx2NibbleLutParams) (hi : Nat) : BitVec 8 :=
  if hi < 4 then BitVec.extractLsb' (8 * hi) 8 p.hiTblU32
  else 0#8

/-- Exact byte-class predicate evaluated by the 2-nibble `vpshufb` LUT for parameters `p`. -/
@[simp] def lutMatchByte (p : Avx2NibbleLutParams) (b : BitVec 8) : Bool :=
  !(((lutLoByte p (b &&& 0x0F#8).toNat &&& lutHiByte p (b >>> 4).toNat) == 0#8))

/-- Exact 64-bit scalar tail bitmask-shift increment (`0#64` or `1#64`) for `mask` and byte `x`. -/
@[simp] def scalarTailVal (mask : BitVec 64) (x : BitVec 8) : BitVec 64 :=
  if BitVec.ult x 64#8 then (mask >>> x.toNat) &&& 1#64 else 0#64

theorem getLane8_respMask0fVec (j : Nat) (hj : j < 32) :
    getLane8 respMask0fVec j = 0x0F#8 := by
  rw [respMask0fVec, avx2BroadcastB, getLane8_ofLaneFn _ j hj]; simp

private theorem getLane8_avx2Vmovq (v : BitVec 64) (j : Nat) (hj : j < 8) :
    getLane8 (avx2Vmovq v) j = BitVec.extractLsb' (8 * j) 8 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLane8, avx2Vmovq, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have hlt64 : 8 * j + i < 64 := by omega
  have hlt256 : 8 * j + i < 256 := by omega
  simp [hi, hlt64, hlt256]

private theorem getLane8_avx2Vmovd (v : BitVec 32) (j : Nat) (hj : j < 32) :
    getLane8 (avx2Vmovd v) j = if j < 4 then BitVec.extractLsb' (8 * j) 8 v else 0#8 := by
  by_cases hj4 : j < 4
  · simp only [hj4, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLane8, avx2Vmovd, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    simp [hi, show 8 * j + i < 32 by omega, show 8 * j + i < 256 by omega]
  · simp only [hj4, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLane8, avx2Vmovd, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge v (8 * j + i) (by omega)]
    simp [hi]

theorem getLane8_loLutVec (p : Avx2NibbleLutParams) (j : Nat) (hj : j < 32) :
    getLane8 (loLutVec p) j = lutLoByte p (j % 16) := by
  have h128 : ∀ k < 16, getLane8 (loLut128 p) k = lutLoByte p k := by
    intro k hk
    unfold loLut128 avx2Punpcklqdq
    rw [getLane8_ofLaneFn _ k (by omega)]
    by_cases hk8 : k < 8
    · simp only [hk8, ↓reduceIte, lutLoByte]
      exact getLane8_avx2Vmovq p.loTblLo64 k hk8
    · simp only [hk8, hk, ↓reduceIte, lutLoByte]
      exact getLane8_avx2Vmovq p.loTblHi64 (k - 8) (by omega)
  unfold loLutVec avx2Inserti128
  have h1ne0 : ((1#8 &&& 1#8) == 0#8) = false := rfl
  rw [h1ne0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [getLane8_ofLaneFn _ j hj]
  by_cases hj16 : j < 16
  · simp only [hj16, ↓reduceIte]
    rw [h128 j hj16, Nat.mod_eq_of_lt hj16]
  · simp only [hj16, ↓reduceIte]
    have hmod : j % 16 = j - 16 := by omega
    rw [h128 (j - 16) (by omega), hmod]

theorem getLane8_hiLutVec (p : Avx2NibbleLutParams) (j : Nat) (hj : j < 32) :
    getLane8 (hiLutVec p) j = lutHiByte p (j % 16) := by
  unfold hiLutVec avx2Inserti128 hiLut128
  have h1ne0 : ((1#8 &&& 1#8) == 0#8) = false := rfl
  rw [h1ne0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [getLane8_ofLaneFn _ j hj]
  by_cases hj16 : j < 16
  · simp only [hj16, ↓reduceIte]
    rw [getLane8_avx2Vmovd p.hiTblU32 j hj, Nat.mod_eq_of_lt hj16]
    rfl
  · simp only [hj16, ↓reduceIte]
    have hmod : j % 16 = j - 16 := by omega
    rw [getLane8_avx2Vmovd p.hiTblU32 (j - 16) (by omega), hmod]
    rfl

private theorem x86_tail_expr_eq_scalarTailVal (mask : BitVec 64) (x : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.extractLsb' 0 32
        ((0#64 &&& ~~~0xFF#64) |||
          BitVec.zeroExtend 64 (if BitVec.ult (BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x))) 64#8 then 1#8 else 0#8)) &&&
       BitVec.extractLsb' 0 32
        (mask >>> (BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x)) &&& 63#8).toNat)) =
    scalarTailVal mask x := by
  have hx_ext : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x)) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 64 by omega]
  rw [hx_ext]
  have h0and : (0#64 &&& ~~~0xFF#64) = 0#64 := by decide
  rw [h0and, BitVec.zero_or]
  unfold scalarTailVal
  cases hult : BitVec.ult x 64#8
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 0#8) = 0#32 := rfl
    rw [h0, BitVec.zero_and]
    rfl
  · simp only [↓reduceIte]
    have h1 : BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 1#8) = 1#32 := rfl
    rw [h1]
    have hlt64 : x.toNat < 64 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hult
      exact hult
    have hand63 : (x &&& 63#8).toNat = x.toNat := by
      have hmask : x &&& 63#8 = x := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have h63 : ∀ k : Fin 8, (63#8 : BitVec 8).getLsbD k.val = decide (k.val < 6) := by decide
        rw [BitVec.getLsbD_and, h63 ⟨i, hi⟩]
        by_cases hi6 : i < 6
        · simp [hi6]
        · simp only [hi6, decide_false, Bool.and_false]
          simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 64 ≤ 2 ^ i := by
            have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hdiv0 : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv0]
      rw [hmask]
    rw [hand63]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
      Nat.zero_add]
    have h1_32 : ∀ k : Fin 32, (1#32 : BitVec 32).getLsbD k.val = decide (k.val = 0) := by decide
    have h1_64 : ∀ k : Fin 64, (1#64 : BitVec 64).getLsbD k.val = decide (k.val = 0) := by decide
    rw [h1_64 ⟨i, hi⟩]
    by_cases hi0 : i = 0
    · subst hi0
      simp [hi]
    · by_cases hi32 : i < 32
      · rw [h1_32 ⟨i, hi32⟩]
        simp [hi, hi32, hi0]
      · simp [hi, hi32, hi0]

/-- **Parameterized 32-Byte AVX2 Chunk Equivalence Theorem (`avx2_chunk32_popcnt_eq_countPredRange`)**:
For ANY nibble-LUT parameter set `p`, ANY memory `mem`, base pointer `base`, and offset `off`,
the exact 32-byte AVX2 pipeline (`vmovdqu` -> `vpsrlw 4` -> `vpand 0x0F` -> `vpshufb lo_lut` &
`hi_lut` -> `vpand` -> `vpcmpeqb 0` -> `vpmovmskb` -> `notl` -> `popcntl`) produces the EXACT
64-bit count `countPredRange (lutMatchByte p) mem base off 32`!
(100% pure Lean kernel proof — ZERO `bv_decide` axioms!) -/
theorem avx2_chunk32_popcnt_eq_countPredRange (p : Avx2NibbleLutParams) (mem : Mem)
    (base : BitVec 64) (off : Nat) :
    let v     := readU256 mem (base + BitVec.ofNat 64 off)
    let hiRaw := avx2Psrlw v 4#8 true
    let lo    := v &&& respMask0fVec
    let mLo   := avx2Pshufb (loLutVec p) lo true
    let hi    := hiRaw &&& respMask0fVec
    let mHi   := avx2Pshufb (hiLutVec p) hi true
    let hit   := mLo &&& mHi
    let eq0   := avx2Pcmpeqb hit 0#256 true
    let mask  := ~~~ (avx2Pmovmskb eq0 true)
    BitVec.zeroExtend 64 (popcnt32 mask) = countPredRange (lutMatchByte p) mem base off 32 := by
  intro v hiRaw lo mLo hi mHi hit eq0 mask
  have hbit : ∀ j : Nat, j < 32 →
      mask.getLsbD j = lutMatchByte p (readU8Bv mem (base + BitVec.ofNat 64 (off + j))) := by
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
      rw [hlo, BitVec.getLsbD_and]; simp
    have hhi_msb : (getLane8 hi j).getLsbD 7 = false := by
      rw [hhi]; simp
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
    have hmLo : getLane8 mLo j = lutLoByte p (getLane8 v j &&& 0x0F#8).toNat := by
      dsimp only [mLo]
      rw [avx2Pshufb, getLane8_ofLaneFn _ j hj]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlo_msb]
      by_cases hj16 : j < 16
      · simp only [hj16, ↓reduceIte, Nat.zero_add]
        rw [getLane8_loLutVec p _ (by omega), Nat.mod_eq_of_lt hlo_lt, hlo_val]
      · simp only [hj16, ↓reduceIte]
        rw [getLane8_loLutVec p _ (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hlo_lt, hlo_val]
    have hmHi : getLane8 mHi j = lutHiByte p (getLane8 v j >>> 4).toNat := by
      dsimp only [mHi]
      rw [avx2Pshufb, getLane8_ofLaneFn _ j hj]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hhi_msb]
      by_cases hj16 : j < 16
      · simp only [hj16, ↓reduceIte, Nat.zero_add]
        rw [getLane8_hiLutVec p _ (by omega), Nat.mod_eq_of_lt hhi_lt, hhi_val]
      · simp only [hj16, ↓reduceIte]
        rw [getLane8_hiLutVec p _ (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hhi_lt, hhi_val]
    have hhit : getLane8 hit j =
        lutLoByte p (getLane8 v j &&& 0x0F#8).toNat &&& lutHiByte p (getLane8 v j >>> 4).toNat := by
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
    rw [hmask, hhit, hlane_v]; rfl
  have hsum : ∀ k ≤ 32, BitVec.ofNat 64 (popcntBits mask k) = countPredRange (lutMatchByte p) mem base off k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
        simp only [popcntBits, countPredRange]
        rw [← ih (by omega), hbit m (by omega)]
        cases lutMatchByte p (readU8Bv mem (base + BitVec.ofNat 64 (off + m)))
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

/-! ## 7. Parameterized Unbounded `∀ n < 2^62` AVX2 + Scalar-Tail Execution Proof -/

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

private theorem bv32_trunc_zext64 (x : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]

-- Parameterized PC-lookup lemmas for `avx2NibbleLutProgDecoded p` (ALL `rfl`, ZERO axioms!).
private theorem find_tpl_00 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x00 = some ⟨0x00, 0x02, .xor32RR .rax .rax⟩ := rfl
private theorem find_tpl_02 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x02 = some ⟨0x02, 0x05, .test64RR .rdx .rdx⟩ := rfl
private theorem find_tpl_05 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x05 = some ⟨0x05, 0x0B, .jcc .le 0xE3⟩ := rfl
private theorem find_tpl_0B (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x0B = some ⟨0x0B, 0x0E, .xor32RR .r8 .r8⟩ := rfl
private theorem find_tpl_0E (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x0E = some ⟨0x0E, 0x12, .cmp64RI .rdx 0x20#64⟩ := rfl
private theorem find_tpl_12 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x12 = some ⟨0x12, 0x18, .jcc .b 0xB5⟩ := rfl
private theorem find_tpl_18 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x18 = some ⟨0x18, 0x1D, .mov32RI .rcx 0x0F#32⟩ := rfl
private theorem find_tpl_1D (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x1D = some ⟨0x1D, 0x21, .vmovdFromR32 .ymm0 .rcx⟩ := rfl
private theorem find_tpl_21 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x21 = some ⟨0x21, 0x26, .vpbroadcastb true .ymm0 (.reg .ymm0)⟩ := rfl
private theorem find_tpl_26 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x26 = some ⟨0x26, 0x30, .mov64RI .rcx p.loTblLo64⟩ := rfl
private theorem find_tpl_30 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x30 = some ⟨0x30, 0x35, .vmovqFromR64 .ymm1 .rcx⟩ := rfl
private theorem find_tpl_35 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x35 = some ⟨0x35, 0x3F, .mov64RI .rcx p.loTblHi64⟩ := rfl
private theorem find_tpl_3F (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x3F = some ⟨0x3F, 0x44, .vmovqFromR64 .ymm2 .rcx⟩ := rfl
private theorem find_tpl_44 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x44 = some ⟨0x44, 0x48, .vpunpcklqdq false .ymm1 .ymm1 (.reg .ymm2)⟩ := rfl
private theorem find_tpl_48 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x48 = some ⟨0x48, 0x4E, .vinserti128 .ymm1 .ymm1 (.reg .ymm1) 1#8⟩ := rfl
private theorem find_tpl_4E (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x4E = some ⟨0x4E, 0x53, .mov32RI .rcx p.hiTblU32⟩ := rfl
private theorem find_tpl_53 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x53 = some ⟨0x53, 0x57, .vmovdFromR32 .ymm2 .rcx⟩ := rfl
private theorem find_tpl_57 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x57 = some ⟨0x57, 0x5D, .vinserti128 .ymm2 .ymm2 (.reg .ymm2) 1#8⟩ := rfl
private theorem find_tpl_5D (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x5D = some ⟨0x5D, 0x61, .vpxor false .ymm3 .ymm3 (.reg .ymm3)⟩ := rfl
private theorem find_tpl_61 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x61 = some ⟨0x61, 0x64, .mov64RR .rcx .rdx⟩ := rfl
private theorem find_tpl_64 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x64 = some ⟨0x64, 0x68, .and64RI .rcx (-32#64)⟩ := rfl
private theorem find_tpl_68 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x68 = some ⟨0x68, 0x70, .nop⟩ := rfl
private theorem find_tpl_70 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x70 = some ⟨0x70, 0x76, .vmovdquLoad true .ymm4 (.mem ⟨some .rdi, some .r8, 1, 0#64⟩)⟩ := rfl
private theorem find_tpl_76 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x76 = some ⟨0x76, 0x7B, .vpsrlwImm true .ymm5 .ymm4 4#8⟩ := rfl
private theorem find_tpl_7B (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x7B = some ⟨0x7B, 0x7F, .vpand true .ymm4 .ymm4 (.reg .ymm0)⟩ := rfl
private theorem find_tpl_7F (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x7F = some ⟨0x7F, 0x84, .vpshufb true .ymm4 .ymm1 (.reg .ymm4)⟩ := rfl
private theorem find_tpl_84 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x84 = some ⟨0x84, 0x88, .vpand true .ymm5 .ymm5 (.reg .ymm0)⟩ := rfl
private theorem find_tpl_88 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x88 = some ⟨0x88, 0x8D, .vpshufb true .ymm5 .ymm2 (.reg .ymm5)⟩ := rfl
private theorem find_tpl_8D (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x8D = some ⟨0x8D, 0x91, .vpand true .ymm4 .ymm5 (.reg .ymm4)⟩ := rfl
private theorem find_tpl_91 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x91 = some ⟨0x91, 0x95, .vpcmpeqb true .ymm4 .ymm4 (.reg .ymm3)⟩ := rfl
private theorem find_tpl_95 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x95 = some ⟨0x95, 0x99, .vpmovmskb true .r9 .ymm4⟩ := rfl
private theorem find_tpl_99 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x99 = some ⟨0x99, 0x9C, .not32R .r9⟩ := rfl
private theorem find_tpl_9C (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0x9C = some ⟨0x9C, 0xA1, .popcnt32 .r9 .r9⟩ := rfl
private theorem find_tpl_A1 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xA1 = some ⟨0xA1, 0xA4, .add64RR .rax .r9⟩ := rfl
private theorem find_tpl_A4 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xA4 = some ⟨0xA4, 0xA8, .add64RI .r8 0x20#64⟩ := rfl
private theorem find_tpl_A8 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xA8 = some ⟨0xA8, 0xAB, .cmp64RR .r8 .rcx⟩ := rfl
private theorem find_tpl_AB (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xAB = some ⟨0xAB, 0xAD, .jcc .b 0x70⟩ := rfl
private theorem find_tpl_AD (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xAD = some ⟨0xAD, 0xB0, .vzeroupper⟩ := rfl
private theorem find_tpl_B0 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xB0 = some ⟨0xB0, 0xB3, .cmp64RR .r8 .rdx⟩ := rfl
private theorem find_tpl_B3 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xB3 = some ⟨0xB3, 0xB5, .jcc .ae 0xE3⟩ := rfl
private theorem find_tpl_B5 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xB5 = some ⟨0xB5, 0xBF, .mov64RI .r9 p.scalarMask64⟩ := rfl
private theorem find_tpl_BF (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xBF = some ⟨0xBF, 0xC0, .nop⟩ := rfl
private theorem find_tpl_C0 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xC0 = some ⟨0xC0, 0xC5, .movzblRM .rcx ⟨some .rdi, some .r8, 1, 0#64⟩⟩ := rfl
private theorem find_tpl_C5 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xC5 = some ⟨0xC5, 0xC8, .xor32RR .r10 .r10⟩ := rfl
private theorem find_tpl_C8 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xC8 = some ⟨0xC8, 0xCB, .cmp8RI .rcx 0x40#8⟩ := rfl
private theorem find_tpl_CB (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xCB = some ⟨0xCB, 0xCF, .setcc8 .b .r10⟩ := rfl
private theorem find_tpl_CF (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xCF = some ⟨0xCF, 0xD2, .mov64RR .r11 .r9⟩ := rfl
private theorem find_tpl_D2 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xD2 = some ⟨0xD2, 0xD5, .shr64RCl .r11⟩ := rfl
private theorem find_tpl_D5 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xD5 = some ⟨0xD5, 0xD8, .and32RR .r10 .r11⟩ := rfl
private theorem find_tpl_D8 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xD8 = some ⟨0xD8, 0xDB, .add64RR .rax .r10⟩ := rfl
private theorem find_tpl_DB (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xDB = some ⟨0xDB, 0xDE, .inc64R .r8⟩ := rfl
private theorem find_tpl_DE (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xDE = some ⟨0xDE, 0xE1, .cmp64RR .r8 .rdx⟩ := rfl
private theorem find_tpl_E1 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xE1 = some ⟨0xE1, 0xE3, .jcc .b 0xC0⟩ := rfl
private theorem find_tpl_E3 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xE3 = some ⟨0xE3, 0xE6, .mov64MR ⟨some .rsi, none, 1, 0#64⟩ .rax⟩ := rfl
private theorem find_tpl_E6 (p : Avx2NibbleLutParams) : findAvx2Instr (avx2NibbleLutProgDecoded p) 0xE6 = some ⟨0xE6, 0xE7, .ret⟩ := rfl

private theorem avx2_tpl_epilogue (p : Avx2NibbleLutParams) (fuel : Nat) (hf : 2 ≤ fuel)
    (retAddr : BitVec 64) (st : Avx2State)
    (hw : st.writable = [(st.rsi, 8#64)])
    (hfault : st.fault = false)
    (hrsp : st.rsp = st.rsp0) :
    execAvx2Loop fuel (avx2NibbleLutProgDecoded p) 0xE3 retAddr st =
      some {
        rax := st.rax, mem := writeU64 st.mem st.rsi st.rax,
        rbx := st.rbx, rbp := st.rbp,
        r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
        rsp := st.rsp0 + 8#64, retPc := retAddr, ymms := st.ymms
      } := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 2 := ⟨fuel - 2, by omega⟩
  have hok : inAnyRangeSpanB st.rsi 8 [(st.rsi, 8#64)] = true := by
    simp only [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self, Bool.or_false]; decide
  unfold execAvx2Loop; rw [find_tpl_E3]; dsimp only [execAvx2Instr]
  simp only [evalAvx2Addr, getGpr64, BitVec.add_zero, hw, hok, ↓reduceIte]
  unfold execAvx2Loop; rw [find_tpl_E6]; dsimp only
  simp [hfault, hrsp]

private theorem avx2_tpl_tail_loop (p : Avx2NibbleLutParams)
    (hTail : ∀ x : BitVec 8, scalarTailVal p.scalarMask64 x = (if lutMatchByte p x then 1#64 else 0#64))
    (rem : Nat) :
    ∀ (idx fuel : Nat) (retAddr : BitVec 64) (st : Avx2State) (n : BitVec 64),
      0 < rem →
      idx + rem = n.toNat →
      n.toNat < 2 ^ 62 →
      11 * rem + 2 ≤ fuel →
      st.r8 = BitVec.ofNat 64 idx →
      st.rdx = n →
      st.r9 = p.scalarMask64 →
      st.rax = countPredRange (lutMatchByte p) st.mem st.rdi 0 idx →
      st.readable = [(st.rdi, n)] →
      st.writable = [(st.rsi, 8#64)] →
      st.fault = false →
      st.rsp = st.rsp0 →
      execAvx2Loop fuel (avx2NibbleLutProgDecoded p) 0xC0 retAddr st =
        some {
          rax := countPredRange (lutMatchByte p) st.mem st.rdi 0 n.toNat,
          mem := writeU64 st.mem st.rsi (countPredRange (lutMatchByte p) st.mem st.rdi 0 n.toNat),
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
      have hinc : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hcmp : BitVec.ult (BitVec.ofNat 64 (idx + 1)) n = decide (idx + 1 < n.toNat) := by
        have h1 := bv64_ult_ofNat (idx + 1) n.toNat (by omega) (by omega)
        simpa [bv64_ofNat_eq] using h1
      unfold execAvx2Loop; rw [find_tpl_C0]; dsimp only [execAvx2Instr]
      simp only [evalAvx2Addr, getGpr64, hr8, hmul1, BitVec.add_zero, hread, hread_ok, ↓reduceIte, setGpr32, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_C5]; dsimp only [execAvx2Instr]
      simp only [getGpr32, getGpr64, BitVec.xor_self, setGpr32, setGpr64, BitVec.setWidth_zero]
      unfold execAvx2Loop; rw [find_tpl_C8]; dsimp only [execAvx2Instr]
      simp only [getGpr8, getGpr64]
      unfold execAvx2Loop; rw [find_tpl_CB]; dsimp only [execAvx2Instr]
      simp only [evalCond, subFlags8, setGpr8, getGpr64, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_CF]; dsimp only [execAvx2Instr]
      simp only [getGpr64, hr9, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_D2]; dsimp only [execAvx2Instr]
      simp only [getGpr64, getGpr8, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_D5]; dsimp only [execAvx2Instr]
      simp only [getGpr32, getGpr64, setGpr32, setGpr64]
      rw [x86_tail_expr_eq_scalarTailVal p.scalarMask64 b8, hTail b8]
      unfold execAvx2Loop; rw [find_tpl_D8]; dsimp only [execAvx2Instr]
      simp only [getGpr64, hrax, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_DB]; dsimp only [execAvx2Instr]
      simp only [getGpr64, hinc, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_DE]; dsimp only [execAvx2Instr]
      simp only [getGpr64, hrdx]
      unfold execAvx2Loop; rw [find_tpl_E1]; dsimp only
      simp only [evalCond, subFlags64, hcmp]
      cases r with
      | zero =>
          have hdone : ¬ (idx + 1 < n.toNat) := by omega
          have heq_n : idx + 1 = n.toNat := by omega
          simp only [hdone, decide_false, Bool.cond_false]
          have hcnt : countPredRange (lutMatchByte p) st.mem st.rdi 0 idx +
              (if lutMatchByte p b8 then 1#64 else 0#64) =
              countPredRange (lutMatchByte p) st.mem st.rdi 0 n.toNat := by
            rw [← heq_n]; simp [countPredRange, b8]
          rw [hcnt]
          exact avx2_tpl_epilogue p f' (by omega) retAddr _ hwrite hfault hrsp
      | succ r' =>
          have hmore : idx + 1 < n.toNat := by omega
          simp only [hmore, decide_true, Bool.cond_true]
          have hcnt : countPredRange (lutMatchByte p) st.mem st.rdi 0 idx +
              (if lutMatchByte p b8 then 1#64 else 0#64) =
              countPredRange (lutMatchByte p) st.mem st.rdi 0 (idx + 1) := by
            simp [countPredRange, b8]
          exact ih (idx + 1) f' retAddr _ n (by omega) (by omega) hn (by omega)
            rfl rfl rfl hcnt rfl hwrite hfault hrsp

private theorem avx2_tpl_vec_loop (p : Avx2NibbleLutParams)
    (hTail : ∀ x : BitVec 8, scalarTailVal p.scalarMask64 x = (if lutMatchByte p x then 1#64 else 0#64))
    (remChunks : Nat) :
    ∀ (m q fuel : Nat) (retAddr : BitVec 64) (st : Avx2State) (n : BitVec 64),
      0 < remChunks →
      m + remChunks = q →
      q = n.toNat / 32 →
      n.toNat < 2 ^ 62 →
      15 * remChunks + 11 * (n.toNat % 32) + 8 ≤ fuel →
      st.r8 = BitVec.ofNat 64 (32 * m) →
      st.rdx = n →
      st.rcx = BitVec.ofNat 64 (32 * q) →
      st.rax = countPredRange (lutMatchByte p) st.mem st.rdi 0 (32 * m) →
      st.ymms .ymm0 = respMask0fVec →
      st.ymms .ymm1 = loLutVec p →
      st.ymms .ymm2 = hiLutVec p →
      st.ymms .ymm3 = 0#256 →
      st.readable = [(st.rdi, n)] →
      st.writable = [(st.rsi, 8#64)] →
      st.fault = false →
      st.rsp = st.rsp0 →
      ∃ post,
        execAvx2Loop fuel (avx2NibbleLutProgDecoded p) 0x70 retAddr st = some post ∧
        post.rax = countPredRange (lutMatchByte p) st.mem st.rdi 0 n.toNat ∧
        post.mem = writeU64 st.mem st.rsi (countPredRange (lutMatchByte p) st.mem st.rdi 0 n.toNat) ∧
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
      unfold execAvx2Loop; rw [find_tpl_70]; dsimp only [execAvx2Instr, readVecSrc]
      simp only [evalAvx2Addr, getGpr64, hr8, hmul1, BitVec.add_zero, hread, hread_ok,
        Bool.false_eq_true, Bool.true_and, ↓reduceIte, setYmm]
      unfold execAvx2Loop; rw [find_tpl_76]; dsimp only [execAvx2Instr, getYmm, setYmm]
      simp only [beq_iff_eq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_tpl_7B]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy0]
      unfold execAvx2Loop; rw [find_tpl_7F]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy1]
      unfold execAvx2Loop; rw [find_tpl_84]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy0]
      unfold execAvx2Loop; rw [find_tpl_88]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy2]
      unfold execAvx2Loop; rw [find_tpl_8D]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_tpl_91]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hy3]
      unfold execAvx2Loop; rw [find_tpl_95]; dsimp only [execAvx2Instr, getYmm, setGpr32, setGpr64]
      simp only [↓reduceIte]
      unfold execAvx2Loop; rw [find_tpl_99]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setGpr32, setGpr64]
      rw [bv32_trunc_zext64]
      unfold execAvx2Loop; rw [find_tpl_9C]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setGpr32, setGpr64]
      rw [bv32_trunc_zext64]
      unfold execAvx2Loop; rw [find_tpl_A1]; dsimp only [execAvx2Instr, getGpr64, setGpr64]
      simp only [hrax]
      unfold execAvx2Loop; rw [find_tpl_A4]; dsimp only [execAvx2Instr, getGpr64, setGpr64]
      simp only [hadd32]
      unfold execAvx2Loop; rw [find_tpl_A8]; dsimp only [execAvx2Instr, getGpr64]
      simp only [hrcx]
      unfold execAvx2Loop; rw [find_tpl_AB]; dsimp only
      simp only [evalCond, subFlags64, hcmp]
      have hchunk := avx2_chunk32_popcnt_eq_countPredRange p st.mem st.rdi (32 * m)
      dsimp only at hchunk
      rw [BitVec.and_comm (avx2Pshufb (hiLutVec p) _ true), hchunk]
      have hcnt_next : countPredRange (lutMatchByte p) st.mem st.rdi 0 (32 * m) +
          countPredRange (lutMatchByte p) st.mem st.rdi (32 * m) 32 =
          countPredRange (lutMatchByte p) st.mem st.rdi 0 (32 * (m + 1)) := by
        have ha := countPredRange_add (lutMatchByte p) st.mem st.rdi 0 (32 * m) 32
        simpa [Nat.zero_add, show 32 * m + 32 = 32 * (m + 1) by omega] using ha.symm
      rw [hcnt_next]
      cases rc with
      | zero =>
          have hdone : ¬ (m + 1 < q) := by omega
          have hm1 : m + 1 = q := by omega
          simp only [hdone, decide_false, Bool.cond_false]
          obtain ⟨f2, rfl⟩ : ∃ f2, f' = f2 + 3 := ⟨f' - 3, by omega⟩
          unfold execAvx2Loop; rw [find_tpl_AD]; dsimp only [execAvx2Instr]
          unfold execAvx2Loop; rw [find_tpl_B0]; dsimp only [execAvx2Instr, getGpr64]
          simp only [hrdx]
          unfold execAvx2Loop; rw [find_tpl_B3]; dsimp only
          have hcmp_tail : BitVec.ult (BitVec.ofNat 64 (32 * (m + 1))) n = decide (n.toNat % 32 ≠ 0) := by
            have h1 := bv64_ult_ofNat (32 * (m + 1)) n.toNat (by omega) (by omega)
            rw [bv64_ofNat_eq] at h1
            rw [h1]
            by_cases hrem : n.toNat % 32 = 0 <;> simp [hrem, show 32 * (m + 1) < n.toNat ↔ n.toNat % 32 ≠ 0 by omega]
          simp only [evalCond, subFlags64, hcmp_tail]
          by_cases hrem : n.toNat % 32 = 0
          · have h32q : 32 * (m + 1) = n.toNat := by omega
            simp only [hrem, ne_eq, not_true_eq_false, decide_false, Bool.not_false, Bool.cond_true]
            rw [h32q]
            refine ⟨_, avx2_tpl_epilogue p f2 (by omega) retAddr _ hwrite hfault hrsp,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [hrem, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.cond_false]
            obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 2 := ⟨f2 - 2, by omega⟩
            unfold execAvx2Loop; rw [find_tpl_B5]; dsimp only [execAvx2Instr, setGpr64]
            unfold execAvx2Loop; rw [find_tpl_BF]; dsimp only [execAvx2Instr]
            refine ⟨_, avx2_tpl_tail_loop p hTail (n.toNat % 32) (32 * (m + 1)) f3 retAddr _ n
              (by omega) (by omega) hn (by omega) rfl rfl rfl rfl rfl hwrite hfault hrsp,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ rc' =>
          have hmore : m + 1 < q := by omega
          simp only [hmore, decide_true, Bool.cond_true]
          exact ih (m + 1) q f' retAddr _ n (by omega) (by omega) hq hn (by omega)
            rfl hrdx rfl rfl
            (by simp [hy0]) (by simp [hy1]) (by simp [hy2]) (by simp [hy3])
            rfl hwrite hfault hrsp

/-- Universal parameterized execution soundness of `buildAvx2NibbleLutBytes p`:
for ANY `p : Avx2NibbleLutParams` whose scalar tail bitmask agrees with its 2-nibble `vpshufb`
LUT on all 256 bytes, `buildAvx2NibbleLutBytes p` computes `countPredRange (lutMatchByte p)` for
ALL `init`, ALL `ymmInit`, and ALL `n < 2^62` within `linearFuel 64 16 n.toNat` steps!
(100% pure Lean kernel proof — ZERO `bv_decide` axioms!) -/
theorem avx2_nibble_lut_exec_correct (p : Avx2NibbleLutParams)
    (hTail : ∀ x : BitVec 8, scalarTailVal p.scalarMask64 x = (if lutMatchByte p x then 1#64 else 0#64)) :
    ∀ (init : MemAbiInitState) (ymmInit : YmmReg → Ymm) (n : BitVec 64),
      unboundedPrecond init n 8#64 →
      ∃ post,
        execX86Avx2Abi (buildAvx2NibbleLutBytes p) [(init.rsi, 8#64)] (linearFuel 64 16 n.toNat)
          { base := init, ymmInit := ymmInit } = some post ∧
        post.rax = countPredRange (lutMatchByte p) init.mem0 init.rdi 0 n.toNat ∧
        post.mem = writeU64 init.mem0 init.rsi (countPredRange (lutMatchByte p) init.mem0 init.rdi 0 n.toNat) ∧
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
  unfold execX86Avx2Abi
  rw [decodeAvx2Program_buildAvx2NibbleLutBytes p]
  dsimp only [initAvx2StateFromAbi]
  have hlin_val : linearFuel 64 16 n.toNat = 64 + n.toNat * 16 := rfl
  obtain ⟨f0, hf0⟩ : ∃ f0, linearFuel 64 16 n.toNat = f0 + 3 := ⟨linearFuel 64 16 n.toNat - 3, by omega⟩
  rw [hf0]
  unfold execAvx2Loop; rw [find_tpl_00]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setGpr32, setGpr64]
  simp only [BitVec.xor_self, BitVec.setWidth_zero]
  unfold execAvx2Loop; rw [find_tpl_02]; dsimp only [execAvx2Instr, getGpr64]
  simp only [hrdx, BitVec.and_self]
  unfold execAvx2Loop; rw [find_tpl_05]; dsimp only [evalCond, logicFlags64]
  have hmsb0 : n.getLsbD 63 = false := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : n.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  simp only [hmsb0, Bool.bne_false]
  have hwr_ok : inAnyRangeSpanB init.rsi 8 [(init.rsi, 8#64)] = true := by
    simp only [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self, Bool.or_false]; decide
  by_cases hn0 : n.toNat = 0
  · have hn_eq0 : n = 0#64 := by apply BitVec.eq_of_toNat_eq; simpa using hn0
    subst hn_eq0
    simp only [beq_self_eq_true, Bool.or_false, Bool.cond_true]
    refine ⟨_, avx2_tpl_epilogue p f0 (by omega) init.retAddr _ rfl rfl rfl,
      ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [countPredRange]
    · simp [countPredRange]
    · exact writeU64_preserves_frame (memFramePreserved_refl _ _) hwr_ok
  · have hne0 : (n == 0#64) = false := by
      cases h : (n == 0#64)
      · rfl
      · have heq := eq_of_beq h; subst heq; simp at hn0
    simp only [hne0, Bool.or_false, Bool.cond_false]
    obtain ⟨f1, hf1⟩ : ∃ f1, f0 = f1 + 3 := ⟨f0 - 3, by omega⟩
    rw [hf1]
    unfold execAvx2Loop; rw [find_tpl_0B]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setGpr32, setGpr64]
    simp only [BitVec.xor_self, BitVec.setWidth_zero]
    unfold execAvx2Loop; rw [find_tpl_0E]; dsimp only [execAvx2Instr, getGpr64]
    unfold execAvx2Loop; rw [find_tpl_12]; dsimp only [evalCond, subFlags64]
    have hlt32 : BitVec.ult n 0x20#64 = decide (n.toNat < 32) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [hlt32]
    by_cases hsmall : n.toNat < 32
    · simp only [hsmall, decide_true, Bool.cond_true]
      obtain ⟨f2, hf2⟩ : ∃ f2, f1 = f2 + 2 := ⟨f1 - 2, by omega⟩
      rw [hf2]
      unfold execAvx2Loop; rw [find_tpl_B5]; dsimp only [execAvx2Instr, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_BF]; dsimp only [execAvx2Instr]
      refine ⟨_, avx2_tpl_tail_loop p hTail n.toNat 0 f2 init.retAddr _ n
        (by omega) (by omega) hn (by omega) rfl rfl rfl rfl hread rfl rfl rfl,
        rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact writeU64_preserves_frame (memFramePreserved_refl _ _) hwr_ok
    · simp only [hsmall, decide_false, Bool.cond_false]
      obtain ⟨f2, hf2⟩ : ∃ f2, f1 = f2 + 16 := ⟨f1 - 16, by omega⟩
      rw [hf2]
      unfold execAvx2Loop; rw [find_tpl_18]; dsimp only [execAvx2Instr, setGpr32, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_1D]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setYmm]
      unfold execAvx2Loop; rw [find_tpl_21]; dsimp only [execAvx2Instr, getYmm, setYmm]
      simp only [beq_iff_eq, ↓reduceIte]
      have hlane0f : getLane8 (avx2Vmovd (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 0x0F#32))) 0 = 0x0F#8 := by decide
      rw [hlane0f]
      unfold execAvx2Loop; rw [find_tpl_26]; dsimp only [execAvx2Instr, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_30]; dsimp only [execAvx2Instr, getGpr64, setYmm]
      unfold execAvx2Loop; rw [find_tpl_35]; dsimp only [execAvx2Instr, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_3F]; dsimp only [execAvx2Instr, getGpr64, setYmm]
      unfold execAvx2Loop; rw [find_tpl_44]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_tpl_48]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_tpl_4E]; dsimp only [execAvx2Instr, setGpr32, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_53]; dsimp only [execAvx2Instr, getGpr32, getGpr64, setYmm]
      rw [bv32_trunc_zext64]
      unfold execAvx2Loop; rw [find_tpl_57]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [beq_iff_eq, ↓reduceIte]
      unfold execAvx2Loop; rw [find_tpl_5D]; dsimp only [execAvx2Instr, readVecSrc, getYmm, setYmm]
      simp only [BitVec.xor_self]
      have hclr0 : clearUpper128 0#256 = 0#256 := by decide
      rw [hclr0]
      unfold execAvx2Loop; rw [find_tpl_61]; dsimp only [execAvx2Instr, getGpr64, setGpr64]
      unfold execAvx2Loop; rw [find_tpl_64]; dsimp only [execAvx2Instr, getGpr64, setGpr64]
      rw [bv64_and_neg32_eq n hn]
      unfold execAvx2Loop; rw [find_tpl_68]; dsimp only [execAvx2Instr]
      have hfuel_vec : 15 * (n.toNat / 32) + 11 * (n.toNat % 32) + 8 ≤ f2 := by omega
      have hclose : ∀ (st70 : Avx2State),
          st70.r8 = 0#64 → st70.rdx = n → st70.rcx = BitVec.ofNat 64 (32 * (n.toNat / 32)) →
          st70.rax = 0#64 →
          st70.ymms .ymm0 = respMask0fVec → st70.ymms .ymm1 = loLutVec p →
          st70.ymms .ymm2 = hiLutVec p → st70.ymms .ymm3 = 0#256 →
          st70.readable = [(st70.rdi, n)] → st70.writable = [(st70.rsi, 8#64)] →
          st70.fault = false → st70.rsp = st70.rsp0 →
          st70.mem = init.mem0 → st70.rdi = init.rdi → st70.rsi = init.rsi →
          st70.rbx = init.rbx0 → st70.rbp = init.rbp0 →
          st70.r12 = init.r12_0 → st70.r13 = init.r13_0 →
          st70.r14 = init.r14_0 → st70.r15 = init.r15_0 → st70.rsp0 = init.rsp0 →
          ∃ post,
            execAvx2Loop f2 (avx2NibbleLutProgDecoded p) 0x70 init.retAddr st70 = some post ∧
            post.rax = countPredRange (lutMatchByte p) init.mem0 init.rdi 0 n.toNat ∧
            post.mem = writeU64 init.mem0 init.rsi (countPredRange (lutMatchByte p) init.mem0 init.rdi 0 n.toNat) ∧
            memFramePreserved init.mem0 post.mem [(init.rsi, 8#64)] ∧
            post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
            post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
            post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
            post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
        intro st70 hr8 hrdx' hrcx hrax hy0 hy1 hy2 hy3 hrd hwr hflt hrsp' hm hrdi hrsi hrbx hrbp hr12 hr13 hr14 hr15 hrsp0
        rcases avx2_tpl_vec_loop p hTail (n.toNat / 32) 0 (n.toNat / 32) f2 init.retAddr st70 n
          (by omega) (by omega) rfl hn hfuel_vec hr8 hrdx' hrcx (by simpa [countPredRange] using hrax)
          hy0 hy1 hy2 hy3 hrd hwr hflt hrsp' with
          ⟨post, hpost, hp_rax, hp_mem, hp_rbx, hp_rbp, hp_r12, hp_r13, hp_r14, hp_r15, hp_rsp, hp_ret⟩
        refine ⟨post, hpost, ?_, ?_, ?_,
          hp_rbx.trans hrbx, hp_rbp.trans hrbp, hp_r12.trans hr12,
          hp_r13.trans hr13, hp_r14.trans hr14, hp_r15.trans hr15,
          by rw [hp_rsp, hrsp0], hp_ret⟩
        · rw [hp_rax, hm, hrdi]
        · rw [hp_mem, hm, hrdi, hrsi]
        · have hfr := execAvx2Loop_frame_preserved hpost
          rw [hm, hwr, hrsi] at hfr; exact hfr
      exact hclose _ rfl rfl rfl rfl
        (by simp [respMask0fVec])
        (by simp [loLutVec, loLut128])
        (by simp [hiLutVec, hiLut128])
        (by simp)
        hread rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## 8. General Decidable Noble SSA Byte-Class Scanner Recognizer & Automated BTV Tactic -/

/-- Decidable check that operand `op` reads only constants or SSA variables in `allowed`. -/
@[simp] def operandInVars (allowed : List Nat) : MemOperand → Bool
  | .imm _ => true
  | .var id => allowed.contains id

/-- Variables directly bound by a pure scalar `MemStmt`. -/
@[simp] def pureStmtDefs : MemStmt → List Nat
  | .bin dst _ _ _ => [dst]
  | .un dst _ _ => [dst]
  | .ite dst _ _ _ _ _ => [dst]
  | _ => []

/-- Variables directly bound by a list of pure scalar `MemStmt`s. -/
@[simp] def pureStmtsDefs : List MemStmt → List Nat
  | [] => []
  | s :: rest => pureStmtDefs s ++ pureStmtsDefs rest

mutual
  /-- Decidable verifier that a single `MemStmt` is pure (zero memory reads/writes, zero loops)
  and reads ONLY variables in `allowed` (returning the extended allowed variable list). -/
  def checkPureClosedStmt (allowed : List Nat) : MemStmt → Option (List Nat)
    | .bin dst _ lhs rhs =>
        if operandInVars allowed lhs && operandInVars allowed rhs then some (dst :: allowed)
        else none
    | .un dst _ arg =>
        if operandInVars allowed arg then some (dst :: allowed)
        else none
    | .ite dst condOp tStmts tYield eStmts eYield =>
        if !operandInVars allowed condOp then none
        else
          match checkPureClosedStmts allowed tStmts, checkPureClosedStmts allowed eStmts with
          | some tAllow, some eAllow =>
              if operandInVars tAllow tYield && operandInVars eAllow eYield then
                some (dst :: allowed)
              else none
          | _, _ => none
    | _ => none

  /-- Decidable verifier that a list of `MemStmt`s is pure and closed over `allowed`. -/
  def checkPureClosedStmts (allowed : List Nat) : List MemStmt → Option (List Nat)
    | [] => some allowed
    | s :: rest =>
        match checkPureClosedStmt allowed s with
        | none => none
        | some allowed' => checkPureClosedStmts allowed' rest
end

private theorem lookupMemEnv_cons_ne (k v : Nat) (val : BitVec 64) (env : MemEnv) (hne : k ≠ v) :
    lookupMemEnv ((k, val) :: env) v = lookupMemEnv env v := by
  simp only [lookupMemEnv]
  have hb : Nat.beq k v = false := beq_false_of_ne hne
  rw [hb]

private theorem evalMemOperand_agree {allowed : List Nat} {env1 env2 : MemEnv} {op : MemOperand}
    (hin : operandInVars allowed op = true)
    (hag : ∀ v ∈ allowed, lookupMemEnv env1 v = lookupMemEnv env2 v) :
    evalMemOperand env1 op = evalMemOperand env2 op := by
  cases op with
  | imm _ => rfl
  | var id =>
      simp only [operandInVars, List.contains_eq_mem, decide_eq_true_eq] at hin
      exact hag id hin

mutual
  private theorem evalPureClosedStmt_indep (s : MemStmt) (allowed allowed' : List Nat)
      (env1 env2 : MemEnv) (m1 m2 : Mem)
      (hchk : checkPureClosedStmt allowed s = some allowed')
      (hag : ∀ v ∈ allowed, lookupMemEnv env1 v = lookupMemEnv env2 v) :
      (evalMemStmt { env := env1, mem := m1 } s).mem = m1 ∧
      evalMemStmtUnbounded { env := env1, mem := m1 } s = evalMemStmt { env := env1, mem := m1 } s ∧
      (∀ v ∈ allowed', lookupMemEnv (evalMemStmt { env := env1, mem := m1 } s).env v =
                       lookupMemEnv (evalMemStmt { env := env2, mem := m2 } s).env v) ∧
      (∀ v, !(pureStmtDefs s).contains v = true →
            lookupMemEnv (evalMemStmt { env := env1, mem := m1 } s).env v = lookupMemEnv env1 v) := by
    match s with
    | .bin dst op lhs rhs =>
        unfold checkPureClosedStmt at hchk
        split at hchk
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          injection hchk with hal; subst hal
          have hl := evalMemOperand_agree hcond.1 hag
          have hr := evalMemOperand_agree hcond.2 hag
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro v hv
            simp only [List.mem_cons] at hv
            simp only [evalMemStmt, hl, hr]
            rcases hv with rfl | hmem
            · simp [lookupMemEnv]
            · by_cases hdv : dst = v
              · subst hdv; simp [lookupMemEnv]
              · rw [lookupMemEnv_cons_ne _ _ _ _ hdv, lookupMemEnv_cons_ne _ _ _ _ hdv]
                exact hag v hmem
          · intro v hnd
            simp only [pureStmtDefs, List.contains_eq_mem, List.mem_singleton, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq] at hnd
            exact lookupMemEnv_cons_ne dst v _ env1 (Ne.symm hnd)
        · cases hchk
    | .un dst op arg =>
        unfold checkPureClosedStmt at hchk
        split at hchk
        · rename_i hcond
          injection hchk with hal; subst hal
          have ha := evalMemOperand_agree hcond hag
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro v hv
            simp only [List.mem_cons] at hv
            simp only [evalMemStmt, ha]
            rcases hv with rfl | hmem
            · simp [lookupMemEnv]
            · by_cases hdv : dst = v
              · subst hdv; simp [lookupMemEnv]
              · rw [lookupMemEnv_cons_ne _ _ _ _ hdv, lookupMemEnv_cons_ne _ _ _ _ hdv]
                exact hag v hmem
          · intro v hnd
            simp only [pureStmtDefs, List.contains_eq_mem, List.mem_singleton, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq] at hnd
            exact lookupMemEnv_cons_ne dst v _ env1 (Ne.symm hnd)
        · cases hchk
    | .ite dst condOp tStmts tYield eStmts eYield =>
        unfold checkPureClosedStmt at hchk
        split at hchk
        · cases hchk
        · rename_i hcond_not
          have hcond : operandInVars allowed condOp = true := by
            cases h : operandInVars allowed condOp
            · rw [h] at hcond_not; simp at hcond_not
            · rfl
          cases ht : checkPureClosedStmts allowed tStmts with
          | none => rw [ht] at hchk; simp at hchk
          | some tAllow =>
              cases he : checkPureClosedStmts allowed eStmts with
              | none => rw [ht, he] at hchk; simp at hchk
              | some eAllow =>
                  rw [ht, he] at hchk; dsimp only at hchk
                  split at hchk
                  · rename_i hyields
                    simp only [Bool.and_eq_true] at hyields
                    injection hchk with hal; subst hal
                    have ⟨ht_mem1, ht_unb, ht_ag, _⟩ :=
                      evalPureClosedStmts_indep tStmts allowed tAllow env1 env2 m1 m2 ht hag
                    have ⟨he_mem1, he_unb, he_ag, _⟩ :=
                      evalPureClosedStmts_indep eStmts allowed eAllow env1 env2 m1 m2 he hag
                    have hc := evalMemOperand_agree hcond hag
                    have htv := evalMemOperand_agree hyields.1 ht_ag
                    have hev := evalMemOperand_agree hyields.2 he_ag
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · simp only [evalMemStmt, ht_mem1, he_mem1, NobleMemSem.condMem_same]
                    · simp only [evalMemStmtUnbounded, evalMemStmt, ht_unb, he_unb]
                    · intro v hv
                      simp only [List.mem_cons] at hv
                      simp only [evalMemStmt, hc, htv, hev]
                      rcases hv with rfl | hmem
                      · simp [lookupMemEnv]
                      · by_cases hdv : dst = v
                        · subst hdv; simp [lookupMemEnv]
                        · rw [lookupMemEnv_cons_ne _ _ _ _ hdv, lookupMemEnv_cons_ne _ _ _ _ hdv]
                          exact hag v hmem
                    · intro v hnd
                      simp only [pureStmtDefs, List.contains_eq_mem, List.mem_singleton, Bool.not_eq_true',
                        decide_eq_false_iff_not, decide_eq_true_eq] at hnd
                      exact lookupMemEnv_cons_ne dst v _ env1 (Ne.symm hnd)
                  · cases hchk
    | .bufLoadU8 _ _ _ | .bufStoreU8 _ _ _ | .bufLoad _ _ _ | .bufStore _ _ _
    | .sliceLoadU8 _ _ _ _ | .sliceStoreU8 _ _ _ _ | .sliceLoad _ _ _ _ | .sliceStore _ _ _ _
    | .iteMulti _ _ _ _ _ _ | .forLoop _ _ _ _ _ _ _ =>
        simp [checkPureClosedStmt] at hchk

  private theorem evalPureClosedStmts_indep (ss : List MemStmt) (allowed allowed' : List Nat)
      (env1 env2 : MemEnv) (m1 m2 : Mem)
      (hchk : checkPureClosedStmts allowed ss = some allowed')
      (hag : ∀ v ∈ allowed, lookupMemEnv env1 v = lookupMemEnv env2 v) :
      (evalMemStmts { env := env1, mem := m1 } ss).mem = m1 ∧
      evalMemStmtsUnbounded { env := env1, mem := m1 } ss = evalMemStmts { env := env1, mem := m1 } ss ∧
      (∀ v ∈ allowed', lookupMemEnv (evalMemStmts { env := env1, mem := m1 } ss).env v =
                       lookupMemEnv (evalMemStmts { env := env2, mem := m2 } ss).env v) ∧
      (∀ v, !(pureStmtsDefs ss).contains v = true →
            lookupMemEnv (evalMemStmts { env := env1, mem := m1 } ss).env v = lookupMemEnv env1 v) := by
    match ss with
    | [] =>
        unfold checkPureClosedStmts at hchk
        injection hchk with hal; subst hal
        exact ⟨rfl, rfl, hag, fun _ _ => rfl⟩
    | s :: rest =>
        unfold checkPureClosedStmts at hchk
        cases hs : checkPureClosedStmt allowed s with
        | none => rw [hs] at hchk; cases hchk
        | some mid =>
            rw [hs] at hchk
            have ⟨hs_mem1, hs_unb, hs_ag, hs_pres⟩ :=
              evalPureClosedStmt_indep s allowed mid env1 env2 m1 m2 hs hag
            have ⟨hs_mem2, _, _, _⟩ :=
              evalPureClosedStmt_indep s allowed mid env2 env1 m2 m1 hs (fun v hv => (hag v hv).symm)
            have hst1 : evalMemStmt { env := env1, mem := m1 } s =
                { env := (evalMemStmt { env := env1, mem := m1 } s).env, mem := m1 } := by
              cases h : evalMemStmt { env := env1, mem := m1 } s; simp [h] at hs_mem1 ⊢; exact hs_mem1
            have hst2 : evalMemStmt { env := env2, mem := m2 } s =
                { env := (evalMemStmt { env := env2, mem := m2 } s).env, mem := m2 } := by
              cases h : evalMemStmt { env := env2, mem := m2 } s; simp [h] at hs_mem2 ⊢; exact hs_mem2
            have ⟨hr_mem, hr_unb, hr_ag, hr_pres⟩ := evalPureClosedStmts_indep rest mid allowed'
              (evalMemStmt { env := env1, mem := m1 } s).env
              (evalMemStmt { env := env2, mem := m2 } s).env
              m1 m2 hchk hs_ag
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [evalMemStmts]; rw [hst1]; exact hr_mem
            · simp only [evalMemStmtsUnbounded, evalMemStmts, hs_unb]; rw [hst1]; exact hr_unb
            · intro v hv
              simp only [evalMemStmts]; rw [hst1, hst2]; exact hr_ag v hv
            · intro v hnd
              have h1 : !(pureStmtDefs s).contains v = true := by
                cases hc : (pureStmtDefs s).contains v
                · rfl
                · exfalso
                  have hm : (pureStmtsDefs (s :: rest)).contains v = true := by
                    simp only [pureStmtsDefs, List.contains_append, hc, Bool.true_or]
                  rw [hm] at hnd; cases hnd
              have h2 : !(pureStmtsDefs rest).contains v = true := by
                cases hc : (pureStmtsDefs rest).contains v
                · rfl
                · exfalso
                  have hm : (pureStmtsDefs (s :: rest)).contains v = true := by
                    simp only [pureStmtsDefs, List.contains_append, hc, Bool.or_true]
                  rw [hm] at hnd; cases hnd
              simp only [evalMemStmts]; rw [hst1, hr_pres v h2, hs_pres v h1]
end

/-- How the final statement of a byte-class scanner loop updates the accumulator `accVar`. -/
inductive ByteClassAccUpdate where
  /-- `yieldVar := accVar + predOp` or `predOp + accVar` (where `predOp` is pure-closed on byte). -/
  | addDelta (predOp : MemOperand)
  /-- `yieldVar := if condOp then (accVar + 1) else accVar`. -/
  | iteInc (condOp : MemOperand)
  deriving DecidableEq, Repr

/-- Structured representation of ANY Noble SSA single-loop byte-class counting scanner. -/
structure ByteClassScannerSpec where
  preStmts   : List MemStmt
  iterVar    : Nat
  accVar     : Nat
  bodyPre    : List MemStmt
  byteVar    : Nat
  predStmts  : List MemStmt
  accUpdate  : ByteClassAccUpdate
  finalDst   : Nat
  deriving Repr

/-- Split a statement list at the first `.forLoop`. -/
private def splitAtFirstForLoop : List MemStmt → Option (List MemStmt × MemStmt × List MemStmt)
  | [] => none
  | s :: rest =>
      match s with
      | .forLoop _ _ _ _ _ _ _ => some ([], s, rest)
      | _ =>
          match splitAtFirstForLoop rest with
          | none => none
          | some (pre, lp, post) => some (s :: pre, lp, post)

private theorem splitAtFirstForLoop_sound {ss pre post : List MemStmt} {lp : MemStmt}
    (h : splitAtFirstForLoop ss = some (pre, lp, post)) :
    ss = pre ++ lp :: post := by
  induction ss generalizing pre with
  | nil => simp [splitAtFirstForLoop] at h
  | cons s rest ih =>
      unfold splitAtFirstForLoop at h
      split at h
      · injection h with h1; injection h1 with hp h2; injection h2 with hl hpo
        subst hp; subst hl; subst hpo; rfl
      · split at h
        · cases h
        · rename_i pre' lp' post' hrec
          injection h with h1; injection h1 with hp h2; injection h2 with hl hpo
          subst hp; subst hl; subst hpo
          simp [ih hrec]

/-- Split a loop body at the first `.bufLoadU8`. -/
private def splitAtFirstBufLoadU8 : List MemStmt → Option (List MemStmt × Nat × MemOperand × MemOperand × List MemStmt)
  | [] => none
  | s :: rest =>
      match s with
      | .bufLoadU8 dst baseOp idxOp => some ([], dst, baseOp, idxOp, rest)
      | _ =>
          match splitAtFirstBufLoadU8 rest with
          | none => none
          | some (pre, dst, b, i, post) => some (s :: pre, dst, b, i, post)

private theorem splitAtFirstBufLoadU8_sound {ss pre post : List MemStmt} {dst : Nat} {b i : MemOperand}
    (h : splitAtFirstBufLoadU8 ss = some (pre, dst, b, i, post)) :
    ss = pre ++ .bufLoadU8 dst b i :: post := by
  induction ss generalizing pre with
  | nil => simp [splitAtFirstBufLoadU8] at h
  | cons s rest ih =>
      unfold splitAtFirstBufLoadU8 at h
      split at h
      · injection h with h1; injection h1 with h2 h3; injection h3 with h4 h5
        injection h5 with h6 h7; injection h7 with h8 h9
        subst h2; subst h4; subst h6; subst h8; subst h9; rfl
      · split at h
        · cases h
        · rename_i pre' dst' b' i' post' hrec
          injection h with h1; injection h1 with h2 h3; injection h3 with h4 h5
          injection h5 with h6 h7; injection h7 with h8 h9
          subst h2; subst h4; subst h6; subst h8; subst h9
          simp [ih hrec]

/-- Split a non-empty list into `(init, last)`. -/
private def splitLastStmt : List MemStmt → Option (List MemStmt × MemStmt)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match splitLastStmt (y :: rest) with
      | none => none
      | some (init, lst) => some (x :: init, lst)

private theorem splitLastStmt_sound {ss init : List MemStmt} {lst : MemStmt}
    (h : splitLastStmt ss = some (init, lst)) :
    ss = init ++ [lst] := by
  induction ss generalizing init with
  | nil => simp [splitLastStmt] at h
  | cons x rest ih =>
      cases rest with
      | nil =>
          simp only [splitLastStmt, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | cons y tail =>
          unfold splitLastStmt at h
          cases hr : splitLastStmt (y :: tail) with
          | none => rw [hr] at h; cases h
          | some p =>
              rw [hr] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp [ih hr]

private def checkAccUpdateStmt (accVar : Nat) (predAllowed : List Nat) (yieldOp : MemOperand)
    (lastStmt : MemStmt) : Option ByteClassAccUpdate :=
  match lastStmt with
  | .bin yieldVar .add lhs rhs =>
      if yieldOp != .var yieldVar then none
      else if lhs == .var accVar && operandInVars predAllowed rhs then some (.addDelta rhs)
      else if rhs == .var accVar && operandInVars predAllowed lhs then some (.addDelta lhs)
      else none
  | .ite yieldVar condOp thenStmts thenYield elseStmts elseYield =>
      if yieldOp != .var yieldVar || !operandInVars predAllowed condOp then none
      else
        match thenStmts, elseStmts with
        | [.bin tVar .add tL tR], [] =>
            let isInc := (tL == .var accVar && tR == .imm 1#64) ||
                         (tR == .var accVar && tL == .imm 1#64)
            if isInc && thenYield == .var tVar && elseYield == .var accVar then
              some (.iteInc condOp)
            else none
        | _, _ => none
  | _ => none

/-- Decidable structural recognizer extracting a `ByteClassScannerSpec` from ANY Noble SSA
`MemProgram` that loops over `buf.u8 %input` (`var 0`) for `0 .. %n` (`var 2`), evaluates any
pure byte-class predicate (equality tree, bitmask shift, or `if/else`), accumulates the count,
stores it into `buf %out_stats[0]` (`var 1`), and returns the count. Fails closed (`none`) on
any program outside this class! -/
def extractByteClassScanner (prog : MemProgram) : Option ByteClassScannerSpec :=
  match splitAtFirstForLoop prog.stmts with
  | none => none
  | some (preStmts, loopStmt, postStmts) =>
    match checkPureClosedStmts [] preStmts with
    | none => none
    | some preAllowed =>
      if (pureStmtsDefs preStmts).contains 0 || (pureStmtsDefs preStmts).contains 1 ||
         (pureStmtsDefs preStmts).contains 2 then none
      else
        match loopStmt, postStmts with
        | .forLoop iterVar (.var 2) [(accVar, initAccOp)] body [yieldOp] [finalDst] _,
          [.bufStore (.var 1) storeIdxOp (.var storeValVar)] =>
            if storeValVar != finalDst || prog.ret != .var finalDst || finalDst == 1 then none
            else if iterVar == 0 || accVar == 0 || iterVar == accVar then none
            else if preAllowed.contains iterVar || preAllowed.contains accVar || preAllowed.contains finalDst then none
            else
              let preEnv := (evalMemStmts { env := [], mem := emptyMem } preStmts).env
              if !operandInVars preAllowed initAccOp || evalMemOperand preEnv initAccOp != 0#64 then none
              else if !operandInVars preAllowed storeIdxOp || evalMemOperand preEnv storeIdxOp != 0#64 then none
              else
                match splitAtFirstBufLoadU8 body with
                | none => none
                | some (bodyPre, byteVar, loadBase, loadIdx, bodyRest) =>
                  if loadBase != .var 0 || loadIdx != .var iterVar || byteVar == accVar then none
                  else
                    match checkPureClosedStmts preAllowed bodyPre with
                    | none => none
                    | some bPreAllowed =>
                      if (pureStmtsDefs bodyPre).contains 0 || (pureStmtsDefs bodyPre).contains iterVar ||
                         (pureStmtsDefs bodyPre).contains accVar then none
                      else
                        match splitLastStmt bodyRest with
                        | none => none
                        | some (predStmts, lastStmt) =>
                          match checkPureClosedStmts (byteVar :: bPreAllowed) predStmts with
                          | none => none
                          | some predAllowed =>
                            if (pureStmtsDefs predStmts).contains accVar then none
                            else
                              match checkAccUpdateStmt accVar predAllowed yieldOp lastStmt with
                              | none => none
                              | some accUpdate =>
                                some {
                                  preStmts := preStmts,
                                  iterVar := iterVar,
                                  accVar := accVar,
                                  bodyPre := bodyPre,
                                  byteVar := byteVar,
                                  predStmts := predStmts,
                                  accUpdate := accUpdate,
                                  finalDst := finalDst
                                }
        | _, _ => none

/-- Compute the pure constant environment prior to the byte load (independent of input byte). -/
def scannerPreEnv (spec : ByteClassScannerSpec) : MemEnv :=
  let stPre := evalMemStmts { env := [], mem := emptyMem } spec.preStmts
  (evalMemStmts stPre spec.bodyPre).env

/-- Evaluate the extracted byte-class scanner increment for a single byte `b : BitVec 8`
using precomputed `preEnv = scannerPreEnv spec`. -/
def evalScannerByteDeltaWithPre (spec : ByteClassScannerSpec) (preEnv : MemEnv) (b : BitVec 8) :
    BitVec 64 :=
  let stByte : MemExecState := { env := (spec.byteVar, BitVec.zeroExtend 64 b) :: preEnv, mem := emptyMem }
  let stPred := evalMemStmts stByte spec.predStmts
  match spec.accUpdate with
  | .addDelta predOp => evalMemOperand stPred.env predOp
  | .iteInc condOp   => if evalMemOperand stPred.env condOp != 0#64 then 1#64 else 0#64

def evalScannerByteDelta (spec : ByteClassScannerSpec) (b : BitVec 8) : BitVec 64 :=
  evalScannerByteDeltaWithPre spec (scannerPreEnv spec) b

private theorem evalMemStmts_append (st : MemExecState) (s1 s2 : List MemStmt) :
    evalMemStmts st (s1 ++ s2) = evalMemStmts (evalMemStmts st s1) s2 := by
  induction s1 generalizing st with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, evalMemStmts, ih]

private theorem evalMemStmtsUnbounded_append (st : MemExecState) (s1 s2 : List MemStmt) :
    evalMemStmtsUnbounded st (s1 ++ s2) = evalMemStmtsUnbounded (evalMemStmtsUnbounded st s1) s2 := by
  induction s1 generalizing st with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, evalMemStmtsUnbounded, ih]

@[simp] private def evalAccDelta (env : MemEnv) : ByteClassAccUpdate → BitVec 64
  | .addDelta predOp => evalMemOperand env predOp
  | .iteInc condOp   => if evalMemOperand env condOp != 0#64 then 1#64 else 0#64

private theorem evalAccUpdateStmt_sound {accVar : Nat} {predAllowed : List Nat}
    {yieldOp : MemOperand} {lastStmt : MemStmt} {accUpdate : ByteClassAccUpdate}
    (envReal envPure : MemEnv) (mem : Mem) (acc : BitVec 64)
    (hacc : lookupMemEnv envReal accVar = acc)
    (hag : ∀ v ∈ predAllowed, lookupMemEnv envReal v = lookupMemEnv envPure v)
    (hupd : checkAccUpdateStmt accVar predAllowed yieldOp lastStmt = some accUpdate) :
    evalMemOperand (evalMemStmt { env := envReal, mem := mem } lastStmt).env yieldOp =
      acc + evalAccDelta envPure accUpdate ∧
    (evalMemStmt { env := envReal, mem := mem } lastStmt).mem = mem := by
  cases lastStmt with
  | bin yieldVar op lhs rhs =>
    cases op with
    | add =>
      unfold checkAccUpdateStmt at hupd
      dsimp only at hupd
      split at hupd; · cases hupd
      rename_i hy_not
      have hyEq : yieldOp = .var yieldVar := by
        cases h : (yieldOp == .var yieldVar)
        · exfalso; exact hy_not (by simp [bne, h])
        · exact eq_of_beq h
      split at hupd
      · rename_i hlr
        simp only [Bool.and_eq_true, beq_iff_eq] at hlr
        rcases hlr with ⟨rfl, hrIn⟩
        injection hupd with hu; subst hu
        have hrg := evalMemOperand_agree hrIn hag
        refine ⟨?_, rfl⟩
        simp only [evalMemStmt, evalAccDelta, hyEq, evalMemBinOp]
        rw [show evalMemOperand envReal (.var accVar) = acc from hacc, hrg]
        simp only [evalMemOperand, lookupMemEnv, Nat.beq_refl]
      · split at hupd
        · rename_i hrl
          simp only [Bool.and_eq_true, beq_iff_eq] at hrl
          rcases hrl with ⟨rfl, hlIn⟩
          injection hupd with hu; subst hu
          have hlg := evalMemOperand_agree hlIn hag
          refine ⟨?_, rfl⟩
          simp only [evalMemStmt, evalAccDelta, hyEq, evalMemBinOp]
          rw [show evalMemOperand envReal (.var accVar) = acc from hacc, hlg, BitVec.add_comm]
          simp only [evalMemOperand, lookupMemEnv, Nat.beq_refl]
        · cases hupd
    | _ => simp [checkAccUpdateStmt] at hupd
  | ite yieldVar condOp thenStmts thenYield elseStmts elseYield =>
    unfold checkAccUpdateStmt at hupd
    dsimp only at hupd
    split at hupd; · cases hupd
    rename_i hc_not
    have hyEq : yieldOp = .var yieldVar := by
      cases h : (yieldOp == .var yieldVar)
      · exfalso; exact hc_not (by simp [bne, h])
      · exact eq_of_beq h
    have hcIn : operandInVars predAllowed condOp = true := by
      cases h : operandInVars predAllowed condOp
      · exfalso; exact hc_not (by simp only [h, Bool.not_false, Bool.or_true])
      · rfl
    split at hupd
    · rename_i tVar tL tR
      split at hupd
      · rename_i hite_ok
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hite_ok
        rcases hite_ok with ⟨⟨hinc, rfl⟩, rfl⟩
        injection hupd with hu; subst hu
        have hcAg := evalMemOperand_agree hcIn hag
        refine ⟨?_, by simp only [evalMemStmt, evalMemStmts, NobleMemSem.condMem_same]⟩
        simp only [evalMemStmt, evalMemStmts, evalAccDelta, hyEq, evalMemBinOp, hcAg]
        rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hcond : (evalMemOperand envPure condOp != 0#64) <;>
            simp [evalMemOperand, lookupMemEnv, hacc, BitVec.add_zero]
        · cases hcond : (evalMemOperand envPure condOp != 0#64) <;>
            simp [evalMemOperand, lookupMemEnv, hacc, BitVec.add_zero, BitVec.add_comm]
      · cases hupd
    · cases hupd
  | _ => simp [checkAccUpdateStmt] at hupd

/-- Pure-kernel soundness of `extractByteClassScanner`: for ANY `prog` accepted by
`extractByteClassScanner` and ANY predicate `pred : BitVec 8 → Bool` matching
`evalScannerByteDelta spec` on all 256 bytes, `evalMemProgramUnboundedSpec prog init n` equals
`(countPredRange pred init.mem0 init.rdi 0 n.toNat, writeU64 init.mem0 init.rsi (...))` for ALL
`init` and ALL `n.toNat < 2^62`! (ZERO `bv_decide` axioms!) -/
theorem extractByteClassScanner_sound {prog : MemProgram} {spec : ByteClassScannerSpec}
    (pred : BitVec 8 → Bool)
    (hext : extractByteClassScanner prog = some spec)
    (hpred : ∀ b : BitVec 8, evalScannerByteDelta spec b = (if pred b then 1#64 else 0#64))
    (init : MemAbiInitState) (n : BitVec 64) (hn : n.toNat < 2 ^ 62) :
    evalMemProgramUnboundedSpec prog init n =
      (countPredRange pred init.mem0 init.rdi 0 n.toNat,
       writeU64 init.mem0 init.rsi (countPredRange pred init.mem0 init.rdi 0 n.toNat)) := by
  unfold extractByteClassScanner at hext
  cases hsp : splitAtFirstForLoop prog.stmts with
  | none => rw [hsp] at hext; cases hext
  | some p1 =>
      rcases p1 with ⟨preStmts, loopStmt, postStmts⟩
      rw [hsp] at hext; dsimp only at hext
      have hstmts_eq := splitAtFirstForLoop_sound hsp
      cases hpreChk : checkPureClosedStmts [] preStmts with
      | none => rw [hpreChk] at hext; cases hext
      | some preAllowed =>
          rw [hpreChk] at hext; dsimp only at hext
          split at hext
          · cases hext
          · rename_i hpreDefs_not
            have hpreDef0 : !(pureStmtsDefs preStmts).contains 0 = true := by
              cases h0 : (pureStmtsDefs preStmts).contains 0
              · rfl
              · exfalso; exact hpreDefs_not (by simp only [h0, Bool.true_or])
            have hpreDef1 : !(pureStmtsDefs preStmts).contains 1 = true := by
              cases h1 : (pureStmtsDefs preStmts).contains 1
              · rfl
              · exfalso; exact hpreDefs_not (by simp only [h1, Bool.true_or, Bool.or_true])
            have hpreDef2 : !(pureStmtsDefs preStmts).contains 2 = true := by
              cases h2 : (pureStmtsDefs preStmts).contains 2
              · rfl
              · exfalso; exact hpreDefs_not (by simp only [h2, Bool.or_true])
            split at hext
            · rename_i iterVar accVar initAccOp body yieldOp finalDst maxUnroll stIdx storeValVar
              split at hext; · cases hext
              rename_i hfd_ok
              split at hext; · cases hext
              rename_i hvars_ok
              split at hext; · cases hext
              rename_i hpreAllow_ok
              split at hext; · cases hext
              rename_i hinit_ok
              split at hext; · cases hext
              rename_i hstidx_ok
              cases hload : splitAtFirstBufLoadU8 body with
              | none => rw [hload] at hext; cases hext
              | some lb =>
                rcases lb with ⟨bodyPre, byteVar, loadBase, loadIdx, bodyRest⟩
                rw [hload] at hext; dsimp only at hext
                have hbody_eq := splitAtFirstBufLoadU8_sound hload
                split at hext; · cases hext
                rename_i hload_ok
                cases hbpreChk : checkPureClosedStmts preAllowed bodyPre with
                | none => rw [hbpreChk] at hext; cases hext
                | some bPreAllowed =>
                  rw [hbpreChk] at hext; dsimp only at hext
                  split at hext; · cases hext
                  rename_i hbpre_defs
                  cases hlast : splitLastStmt bodyRest with
                  | none => rw [hlast] at hext; cases hext
                  | some ls =>
                    rcases ls with ⟨predStmts, lastStmt⟩
                    rw [hlast] at hext; dsimp only at hext
                    have hrest_eq := splitLastStmt_sound hlast
                    cases hpredChk : checkPureClosedStmts (byteVar :: bPreAllowed) predStmts with
                    | none => rw [hpredChk] at hext; cases hext
                    | some predAllowed =>
                      rw [hpredChk] at hext; dsimp only at hext
                      split at hext; · cases hext
                      rename_i hpred_acc_not
                      cases hupd : checkAccUpdateStmt accVar predAllowed yieldOp lastStmt with
                      | none => rw [hupd] at hext; cases hext
                      | some accUpdate =>
                        rw [hupd] at hext
                        simp only [Option.some.injEq] at hext
                        subst hext
                        have hstValEq : storeValVar = finalDst := by
                          cases h : (storeValVar == finalDst)
                          · exfalso; exact hfd_ok (by simp [bne, h])
                          · exact eq_of_beq h
                        have hretEq : prog.ret = .var finalDst := by
                          cases h : (prog.ret == .var finalDst)
                          · exfalso; exact hfd_ok (by simp [bne, h])
                          · exact eq_of_beq h
                        have hfdNe1 : finalDst ≠ 1 := by
                          intro heq; subst heq; exact hfd_ok (by simp)
                        have hiterNe0 : iterVar ≠ 0 := by
                          intro heq; subst heq; exact hvars_ok (by simp)
                        have haccNe0 : accVar ≠ 0 := by
                          intro heq; subst heq; exact hvars_ok (by simp)
                        have hiterNeAcc : iterVar ≠ accVar := by
                          intro heq; subst heq; exact hvars_ok (by simp)
                        have hiterNotPre : iterVar ∉ preAllowed := by
                          intro hm
                          have hc : preAllowed.contains iterVar = true := List.contains_iff_mem.mpr hm
                          exact hpreAllow_ok (by simp only [hc, Bool.true_or])
                        have haccNotPre : accVar ∉ preAllowed := by
                          intro hm
                          have hc : preAllowed.contains accVar = true := List.contains_iff_mem.mpr hm
                          exact hpreAllow_ok (by simp only [hc, Bool.true_or, Bool.or_true])
                        have hfdNotPre : finalDst ∉ preAllowed := by
                          intro hm
                          have hc : preAllowed.contains finalDst = true := List.contains_iff_mem.mpr hm
                          exact hpreAllow_ok (by simp only [hc, Bool.or_true])
                        have hloadBaseEq : loadBase = .var 0 := by
                          cases h : (loadBase == .var 0)
                          · exfalso; exact hload_ok (by simp [bne, h])
                          · exact eq_of_beq h
                        have hloadIdxEq : loadIdx = .var iterVar := by
                          cases h : (loadIdx == .var iterVar)
                          · exfalso; exact hload_ok (by simp [bne, h])
                          · exact eq_of_beq h
                        have hbyteNeAcc : byteVar ≠ accVar := by
                          intro heq; subst heq; exact hload_ok (by simp)
                        have hinitIn : operandInVars preAllowed initAccOp = true := by
                          cases h : operandInVars preAllowed initAccOp
                          · exfalso; exact hinit_ok (by simp only [h, Bool.not_false, Bool.true_or])
                          · rfl
                        have hinitZero : evalMemOperand (evalMemStmts { env := [], mem := emptyMem } preStmts).env initAccOp = 0#64 := by
                          cases h : (evalMemOperand (evalMemStmts { env := [], mem := emptyMem } preStmts).env initAccOp == 0#64)
                          · exfalso; exact hinit_ok (by simp only [bne, h, Bool.not_false, Bool.or_true])
                          · exact eq_of_beq h
                        have hstIdxIn : operandInVars preAllowed stIdx = true := by
                          cases h : operandInVars preAllowed stIdx
                          · exfalso; exact hstidx_ok (by simp only [h, Bool.not_false, Bool.true_or])
                          · rfl
                        have hstIdxZero : evalMemOperand (evalMemStmts { env := [], mem := emptyMem } preStmts).env stIdx = 0#64 := by
                          cases h : (evalMemOperand (evalMemStmts { env := [], mem := emptyMem } preStmts).env stIdx == 0#64)
                          · exfalso; exact hstidx_ok (by simp only [bne, h, Bool.not_false, Bool.or_true])
                          · exact eq_of_beq h
                        have hbpreDef0 : !(pureStmtsDefs bodyPre).contains 0 = true := by
                          cases h : (pureStmtsDefs bodyPre).contains 0
                          · rfl
                          · exfalso; exact hbpre_defs (by simp only [h, Bool.true_or])
                        have hbpreDefIter : !(pureStmtsDefs bodyPre).contains iterVar = true := by
                          cases h : (pureStmtsDefs bodyPre).contains iterVar
                          · rfl
                          · exfalso; exact hbpre_defs (by simp only [h, Bool.true_or, Bool.or_true])
                        have hbpreDefAcc : !(pureStmtsDefs bodyPre).contains accVar = true := by
                          cases h : (pureStmtsDefs bodyPre).contains accVar
                          · rfl
                          · exfalso; exact hbpre_defs (by simp only [h, Bool.or_true])
                        have hpredDefAcc : !(pureStmtsDefs predStmts).contains accVar = true := by
                          cases h : (pureStmtsDefs predStmts).contains accVar
                          · rfl
                          · exfalso; exact hpred_acc_not h
                        have hmkEq : ∀ (s : MemExecState) (m : Mem), s.mem = m → s = { env := s.env, mem := m } := by
                          intro ⟨_, _⟩ _ hm; cases hm; rfl
                        let initEnv := initMemEnv [init.rdi, init.rsi, n, init.rcx, init.r8_0, init.r9_0]
                        have ⟨hpreMem, hpreUnb, hpreAg, hprePres⟩ :=
                          evalPureClosedStmts_indep preStmts [] preAllowed initEnv [] init.mem0 emptyMem hpreChk (by intro _ h; cases h)
                        let stPreReal := evalMemStmts { env := initEnv, mem := init.mem0 } preStmts
                        let stPrePure := evalMemStmts { env := [], mem := emptyMem } preStmts
                        have hpre0 : lookupMemEnv stPreReal.env 0 = init.rdi := by
                          rw [hprePres 0 hpreDef0]; rfl
                        have hpre1 : lookupMemEnv stPreReal.env 1 = init.rsi := by
                          rw [hprePres 1 hpreDef1]; rfl
                        have hpre2 : lookupMemEnv stPreReal.env 2 = n := by
                          rw [hprePres 2 hpreDef2]; rfl
                        have hinitValReal : evalMemOperand stPreReal.env initAccOp = 0#64 := by
                          rw [evalMemOperand_agree hinitIn hpreAg, hinitZero]
                        have hstep : ∀ (iBv acc : BitVec 64),
                            evalLoopBodyStep stPreReal.env iterVar [accVar] body [yieldOp] iBv ([acc], init.mem0) =
                              ([acc + (if pred (readU8Bv init.mem0 (init.rdi + iBv)) then 1#64 else 0#64)], init.mem0) := by
                          intro iBv acc
                          unfold evalLoopBodyStep
                          simp only [bindMany]
                          let envLoop := (iterVar, iBv) :: (accVar, acc) :: stPreReal.env
                          have hloopAgPre : ∀ v ∈ preAllowed, lookupMemEnv envLoop v = lookupMemEnv stPrePure.env v := by
                            intro v hv
                            have hne1 : iterVar ≠ v := fun heq => hiterNotPre (heq ▸ hv)
                            have hne2 : accVar ≠ v := fun heq => haccNotPre (heq ▸ hv)
                            rw [lookupMemEnv_cons_ne _ _ _ _ hne1, lookupMemEnv_cons_ne _ _ _ _ hne2]
                            exact hpreAg v hv
                          have ⟨hbpreMem, _, hbpreAg, hbprePres⟩ :=
                            evalPureClosedStmts_indep bodyPre preAllowed bPreAllowed envLoop stPrePure.env init.mem0 emptyMem hbpreChk hloopAgPre
                          let stBPreReal := evalMemStmts { env := envLoop, mem := init.mem0 } bodyPre
                          let stBPrePure := evalMemStmts { env := stPrePure.env, mem := emptyMem } bodyPre
                          have hstBPrePure_eq : stBPrePure = evalMemStmts stPrePure bodyPre := by
                            have hpm : stPrePure.mem = emptyMem :=
                              (evalPureClosedStmts_indep preStmts [] preAllowed [] [] emptyMem emptyMem hpreChk (by intro _ h; cases h)).1
                            exact congrArg (fun s => evalMemStmts s bodyPre) (hmkEq stPrePure emptyMem hpm).symm
                          have hbp0 : lookupMemEnv stBPreReal.env 0 = init.rdi := by
                            rw [hbprePres 0 hbpreDef0, lookupMemEnv_cons_ne _ _ _ _ hiterNe0,
                                lookupMemEnv_cons_ne _ _ _ _ haccNe0, hpre0]
                          have hbpIter : lookupMemEnv stBPreReal.env iterVar = iBv := by
                            rw [hbprePres iterVar hbpreDefIter]; simp [envLoop, lookupMemEnv]
                          have hbpAcc : lookupMemEnv stBPreReal.env accVar = acc := by
                            rw [hbprePres accVar hbpreDefAcc, lookupMemEnv_cons_ne _ _ _ _ hiterNeAcc]
                            simp [lookupMemEnv]
                          let b8 : BitVec 8 := readU8Bv init.mem0 (init.rdi + iBv)
                          let envByteReal := (byteVar, BitVec.zeroExtend 64 b8) :: stBPreReal.env
                          let envBytePure := (byteVar, BitVec.zeroExtend 64 b8) :: stBPrePure.env
                          have hbyteAg : ∀ v ∈ byteVar :: bPreAllowed,
                              lookupMemEnv envByteReal v = lookupMemEnv envBytePure v := by
                            intro v hv
                            simp only [List.mem_cons] at hv
                            rcases hv with rfl | hm
                            · simp [envByteReal, envBytePure, lookupMemEnv]
                            · by_cases hbv : byteVar = v
                              · subst hbv; simp [envByteReal, envBytePure, lookupMemEnv]
                              · rw [lookupMemEnv_cons_ne _ _ _ _ hbv, lookupMemEnv_cons_ne _ _ _ _ hbv]
                                exact hbpreAg v hm
                          have ⟨hpredMem, _, hpredAg, hpredPres⟩ :=
                            evalPureClosedStmts_indep predStmts (byteVar :: bPreAllowed) predAllowed envByteReal envBytePure init.mem0 emptyMem hpredChk hbyteAg
                          let stPredReal := evalMemStmts { env := envByteReal, mem := init.mem0 } predStmts
                          let stPredPure := evalMemStmts { env := envBytePure, mem := emptyMem } predStmts
                          have hpredAcc : lookupMemEnv stPredReal.env accVar = acc := by
                            rw [hpredPres accVar hpredDefAcc, lookupMemEnv_cons_ne _ _ _ _ hbyteNeAcc, hbpAcc]
                          have ⟨hupdVal, hupdMem⟩ :=
                            evalAccUpdateStmt_sound stPredReal.env stPredPure.env init.mem0 acc hpredAcc hpredAg hupd
                          have hdelta_eq : evalAccDelta stPredPure.env accUpdate =
                              (if pred b8 then 1#64 else 0#64) := by
                            have hpb := hpred b8
                            unfold evalScannerByteDelta evalScannerByteDeltaWithPre scannerPreEnv at hpb
                            dsimp only at hpb
                            rw [← hstBPrePure_eq] at hpb
                            exact hpb
                          have hbody_eval : evalMemStmts { env := envLoop, mem := init.mem0 } body =
                              evalMemStmt { env := stPredReal.env, mem := init.mem0 } lastStmt := by
                            rw [hbody_eq, hrest_eq, evalMemStmts_append]
                            change evalMemStmts stBPreReal (.bufLoadU8 byteVar loadBase loadIdx :: (predStmts ++ [lastStmt])) = _
                            rw [hmkEq stBPreReal init.mem0 hbpreMem]
                            simp only [evalMemStmts, evalMemStmt, hloadBaseEq, hloadIdxEq,
                              evalMemOperand, hbp0, hbpIter, readU8Zext64]
                            rw [evalMemStmts_append]
                            change evalMemStmts stPredReal [lastStmt] = _
                            rw [hmkEq stPredReal init.mem0 hpredMem]; rfl
                          rw [hbody_eval]
                          simp only [evalOperands, hupdVal, hupdMem, hdelta_eq]
                          rfl
                        have hiter : ∀ k : Nat,
                            evalIterN (evalLoopBodyStep stPreReal.env iterVar [accVar] body [yieldOp])
                              k ([0#64], init.mem0) =
                            ([countPredRange pred init.mem0 init.rdi 0 k], init.mem0) := by
                          intro k
                          induction k with
                          | zero => simp [evalIterN, countPredRange]
                          | succ m ih =>
                              rw [evalIterN_succ, ih]
                              simp only [countPredRange, Nat.zero_add]
                              exact hstep (BitVec.ofNat 64 m) (countPredRange pred init.mem0 init.rdi 0 m)
                        have htrip : (if BitVec.slt 0#64 n then n.toNat else 0) = n.toNat := by
                          by_cases h0 : n.toNat = 0
                          · simp [h0]
                          · have hslt : BitVec.slt 0#64 n = true := by
                              rw [BitVec.slt, decide_eq_true_iff]
                              have hz : (0#64 : BitVec 64).toInt = 0 := rfl
                              rw [hz, BitVec.toInt_eq_toNat_cond]
                              split <;> omega
                            simp [hslt]
                        have hstPreEq : stPreReal = { env := stPreReal.env, mem := init.mem0 } :=
                          hmkEq stPreReal init.mem0 hpreMem
                        have hpostIdx : evalMemOperand ((finalDst, countPredRange pred init.mem0 init.rdi 0 n.toNat) :: stPreReal.env) stIdx = 0#64 := by
                          have hagPost : ∀ v ∈ preAllowed,
                              lookupMemEnv ((finalDst, countPredRange pred init.mem0 init.rdi 0 n.toNat) :: stPreReal.env) v =
                              lookupMemEnv stPrePure.env v := by
                            intro v hv
                            have hne : finalDst ≠ v := fun heq => hfdNotPre (heq ▸ hv)
                            rw [lookupMemEnv_cons_ne _ _ _ _ hne]
                            exact hpreAg v hv
                          rw [evalMemOperand_agree hstIdxIn hagPost, hstIdxZero]
                        have hpost1 : lookupMemEnv ((finalDst, countPredRange pred init.mem0 init.rdi 0 n.toNat) :: stPreReal.env) 1 = init.rsi := by
                          rw [lookupMemEnv_cons_ne _ _ _ _ hfdNe1, hpre1]
                        have hfin : evalMemStmtsUnbounded { env := initEnv, mem := init.mem0 } prog.stmts =
                            { env := (finalDst, countPredRange pred init.mem0 init.rdi 0 n.toNat) :: stPreReal.env,
                              mem := writeU64 init.mem0 init.rsi (countPredRange pred init.mem0 init.rdi 0 n.toNat) } := by
                          rw [hstmts_eq, evalMemStmtsUnbounded_append]
                          rw [hpreUnb]
                          change evalMemStmtsUnbounded stPreReal _ = _
                          rw [hstPreEq]
                          simp only [evalMemStmtsUnbounded, evalMemStmtUnbounded, List.map,
                            show evalMemOperand stPreReal.env (.var 2) = n from hpre2,
                            htrip, hinitValReal, hiter n.toNat, bindMany, hstValEq, hpostIdx,
                            show evalMemOperand ((finalDst, countPredRange pred init.mem0 init.rdi 0 n.toNat) :: stPreReal.env) (.var 1) = init.rsi from hpost1,
                            show evalMemOperand ((finalDst, countPredRange pred init.mem0 init.rdi 0 n.toNat) :: stPreReal.env) (.var finalDst) =
                                 countPredRange pred init.mem0 init.rdi 0 n.toNat from by simp [evalMemOperand, lookupMemEnv],
                            show (0#64 <<< 3#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
                        simp only [evalMemProgramUnboundedSpec, evalMemProgramUnbounded]
                        change (evalMemOperand (evalMemStmtsUnbounded { env := initEnv, mem := init.mem0 } prog.stmts).env prog.ret,
                                (evalMemStmtsUnbounded { env := initEnv, mem := init.mem0 } prog.stmts).mem) = _
                        rw [hfin, hretEq]
                        simp only [evalMemOperand, lookupMemEnv, Nat.beq_refl]
            · cases hext

/-! ## 9. Master Pure-Kernel AVX2 BTV Validator, Master Theorem & `avx2_nibble_lut_btv_prove` Tactic -/

/-- Compiled pure byte-predicate expression with ZERO `lookupMemEnv` calls during 256-byte kernel
evaluation (gives ~30× faster pure-kernel `decide` on deep equality-tree SSA programs!). -/
private inductive ByteExpr where
  | byte : ByteExpr
  | imm  : BitVec 64 → ByteExpr
  | bin  : MemBinOp → ByteExpr → ByteExpr → ByteExpr
  | un   : MemUnOp → ByteExpr → ByteExpr
  | ite  : ByteExpr → ByteExpr → ByteExpr → ByteExpr

private def evalNatBinOp (op : MemBinOp) (a b : Nat) : Nat :=
  match op with
  | .eq  => if Nat.beq a b then 1 else 0
  | .ne  => if Nat.beq a b then 0 else 1
  | .or  => if Nat.beq a 0 then b else if Nat.beq b 0 then a else Nat.lor a b
  | .and => if Nat.beq a 0 then 0 else if Nat.beq b 0 then 0 else Nat.land a b
  | .shr => Nat.shiftRight a (Nat.land b 63)
  | .lt  =>
      if Nat.blt a 9223372036854775808 && Nat.blt b 9223372036854775808 then
        if Nat.blt a b then 1 else 0
      else (evalMemBinOp .lt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat
  | _ => (evalMemBinOp op (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat

private theorem evalNatBinOp_eq (op : MemBinOp) (a b : BitVec 64) :
    evalNatBinOp op a.toNat b.toNat = (evalMemBinOp op a b).toNat := by
  have ha_of : BitVec.ofNat 64 a.toNat = a := BitVec.eq_of_toNat_eq (by simp)
  have hb_of : BitVec.ofNat 64 b.toNat = b := BitVec.eq_of_toNat_eq (by simp)
  cases op with
  | eq =>
      unfold evalNatBinOp evalMemBinOp
      by_cases h : a = b
      · subst h; simp
      · have hne : Nat.beq a.toNat b.toNat = false := beq_false_of_ne (fun heq => h (BitVec.eq_of_toNat_eq heq))
        have hbe : (a == b) = false := beq_false_of_ne h
        simp [hne, hbe]
  | ne =>
      unfold evalNatBinOp evalMemBinOp
      by_cases h : a = b
      · subst h; simp
      · have hne : Nat.beq a.toNat b.toNat = false := beq_false_of_ne (fun heq => h (BitVec.eq_of_toNat_eq heq))
        have hbe : (a == b) = false := beq_false_of_ne h
        simp [hne, bne, hbe]
  | or =>
      unfold evalNatBinOp evalMemBinOp
      by_cases ha : a.toNat = 0
      · have ha0 : a = 0#64 := BitVec.eq_of_toNat_eq (by simpa using ha)
        subst ha0; simp
      · have hane : Nat.beq a.toNat 0 = false := beq_false_of_ne ha
        by_cases hb : b.toNat = 0
        · have hb0 : b = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hb)
          subst hb0; simp [hane]
        · have hbne : Nat.beq b.toNat 0 = false := beq_false_of_ne hb
          simp [hane, hbne, BitVec.toNat_or]
  | and =>
      unfold evalNatBinOp evalMemBinOp
      by_cases ha : a.toNat = 0
      · have ha0 : a = 0#64 := BitVec.eq_of_toNat_eq (by simpa using ha)
        subst ha0; simp
      · have hane : Nat.beq a.toNat 0 = false := beq_false_of_ne ha
        by_cases hb : b.toNat = 0
        · have hb0 : b = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hb)
          subst hb0; simp [hane]
        · have hbne : Nat.beq b.toNat 0 = false := beq_false_of_ne hb
          simp [hane, hbne, BitVec.toNat_and]
  | shr =>
      unfold evalNatBinOp evalMemBinOp
      have h1 : (a >>> (b &&& 63#64)).toNat = a.toNat >>> (b &&& 63#64).toNat := rfl
      rw [h1, BitVec.toNat_and]
      rfl
  | lt =>
      simp only [evalNatBinOp]
      split
      · rename_i hlt63
        have ha63 : 2 * a.toNat < 2 ^ 64 := by
          simp only [Bool.and_eq_true, Nat.blt_eq] at hlt63; omega
        have hb63 : 2 * b.toNat < 2 ^ 64 := by
          simp only [Bool.and_eq_true, Nat.blt_eq] at hlt63; omega
        have hslt : BitVec.slt a b = decide (a.toNat < b.toNat) := by
          rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
          simp [ha63, hb63]
        simp only [evalMemBinOp, hslt]
        by_cases hab : a.toNat < b.toNat
        · have hblt : Nat.blt a.toNat b.toNat = true := Nat.blt_eq.mpr hab
          simp [hab, hblt]
        · have hblt : Nat.blt a.toNat b.toNat = false := by
            cases h : Nat.blt a.toNat b.toNat
            · rfl
            · exact absurd (Nat.blt_eq.mp h) hab
          simp [hab, hblt]
      · simp only [ha_of, hb_of]
  | _ =>
      simp only [evalNatBinOp, ha_of, hb_of]

private def evalByteExpr (b64 : BitVec 64) : ByteExpr → BitVec 64
  | .byte => b64
  | .imm v => v
  | .bin op l r => evalMemBinOp op (evalByteExpr b64 l) (evalByteExpr b64 r)
  | .un op a => evalMemUnOp op (evalByteExpr b64 a)
  | .ite c t e => cond (evalByteExpr b64 c != 0#64) (evalByteExpr b64 t) (evalByteExpr b64 e)

/-- Pure `Nat`-primitive evaluator for `ByteExpr` (ZERO `BitVec` arithmetic inside the 256-byte
kernel loop — ~100× faster pure-kernel `decide`!). -/
private def evalByteExprNat (k : Nat) : ByteExpr → Nat
  | .byte => k
  | .imm v => v.toNat
  | .bin op l r => evalNatBinOp op (evalByteExprNat k l) (evalByteExprNat k r)
  | .un op a => (evalMemUnOp op (BitVec.ofNat 64 (evalByteExprNat k a))).toNat
  | .ite c t e =>
      if Nat.beq (evalByteExprNat k c) 0 then evalByteExprNat k e else evalByteExprNat k t

private theorem evalByteExprNat_sound (b : BitVec 8) (e : ByteExpr) :
    evalByteExprNat b.toNat e = (evalByteExpr (BitVec.zeroExtend 64 b) e).toNat := by
  induction e with
  | byte =>
      simp only [evalByteExprNat, evalByteExpr, BitVec.toNat_setWidth]
      exact (Nat.mod_eq_of_lt (by have := b.isLt; omega)).symm
  | imm v => rfl
  | bin op l r ihl ihr =>
      simp only [evalByteExprNat, evalByteExpr, ihl, ihr]
      exact evalNatBinOp_eq op _ _
  | un op a iha =>
      simp only [evalByteExprNat, evalByteExpr, iha]
      have h : BitVec.ofNat 64 (evalByteExpr (BitVec.zeroExtend 64 b) a).toNat =
          evalByteExpr (BitVec.zeroExtend 64 b) a := BitVec.eq_of_toNat_eq (by simp)
      rw [h]
  | ite c t e ihc iht ihe =>
      simp only [evalByteExprNat, evalByteExpr, ihc, iht, ihe]
      by_cases h0 : (evalByteExpr (BitVec.zeroExtend 64 b) c).toNat = 0
      · have hbv : evalByteExpr (BitVec.zeroExtend 64 b) c = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
        simp [hbv]
      · have hne : Nat.beq (evalByteExpr (BitVec.zeroExtend 64 b) c).toNat 0 = false := beq_false_of_ne h0
        have hbn : (evalByteExpr (BitVec.zeroExtend 64 b) c != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq; rw [heq] at h0; simp at h0
        simp [hne, hbn]

private def lookupByteExpr : List (Nat × ByteExpr) → Nat → ByteExpr
  | [], _ => .imm 0#64
  | (k, e) :: rest, id => match Nat.beq k id with | true => e | false => lookupByteExpr rest id

private def compileOperand (cenv : List (Nat × ByteExpr)) : MemOperand → ByteExpr
  | .imm v => .imm v
  | .var id => lookupByteExpr cenv id

mutual
  private def compilePureStmt (cenv : List (Nat × ByteExpr)) : MemStmt → Option (List (Nat × ByteExpr))
    | .bin dst op lhs rhs =>
        some ((dst, .bin op (compileOperand cenv lhs) (compileOperand cenv rhs)) :: cenv)
    | .un dst op arg =>
        some ((dst, .un op (compileOperand cenv arg)) :: cenv)
    | .ite dst condOp tStmts tYield eStmts eYield =>
        match compilePureStmts cenv tStmts, compilePureStmts cenv eStmts with
        | some tEnv, some eEnv =>
            some ((dst, .ite (compileOperand cenv condOp)
                             (compileOperand tEnv tYield)
                             (compileOperand eEnv eYield)) :: cenv)
        | _, _ => none
    | _ => none

  private def compilePureStmts (cenv : List (Nat × ByteExpr)) : List MemStmt → Option (List (Nat × ByteExpr))
    | [] => some cenv
    | s :: rest =>
        match compilePureStmt cenv s with
        | none => none
        | some cenv' => compilePureStmts cenv' rest
end

private theorem compileOperand_sound (b64 : BitVec 64) (cenv : List (Nat × ByteExpr))
    (env : MemEnv) (op : MemOperand)
    (hag : ∀ v, evalByteExpr b64 (lookupByteExpr cenv v) = lookupMemEnv env v) :
    evalByteExpr b64 (compileOperand cenv op) = evalMemOperand env op := by
  cases op with
  | imm _ => rfl
  | var id => exact hag id

mutual
  private theorem compilePureStmt_sound (b64 : BitVec 64) (s : MemStmt)
      (cenv cenv' : List (Nat × ByteExpr)) (env : MemEnv) (m : Mem)
      (hcomp : compilePureStmt cenv s = some cenv')
      (hag : ∀ v, evalByteExpr b64 (lookupByteExpr cenv v) = lookupMemEnv env v) :
      (evalMemStmt { env := env, mem := m } s).mem = m ∧
      (∀ v, evalByteExpr b64 (lookupByteExpr cenv' v) =
            lookupMemEnv (evalMemStmt { env := env, mem := m } s).env v) := by
    match s with
    | .bin dst op lhs rhs =>
        simp only [compilePureStmt, Option.some.injEq] at hcomp; subst hcomp
        refine ⟨rfl, fun v => ?_⟩
        simp only [lookupByteExpr, evalMemStmt, lookupMemEnv]
        cases Nat.beq dst v
        · exact hag v
        · simp only [evalByteExpr, compileOperand_sound b64 cenv env lhs hag,
            compileOperand_sound b64 cenv env rhs hag]
    | .un dst op arg =>
        simp only [compilePureStmt, Option.some.injEq] at hcomp; subst hcomp
        refine ⟨rfl, fun v => ?_⟩
        simp only [lookupByteExpr, evalMemStmt, lookupMemEnv]
        cases Nat.beq dst v
        · exact hag v
        · simp only [evalByteExpr, compileOperand_sound b64 cenv env arg hag]
    | .ite dst condOp tStmts tYield eStmts eYield =>
        unfold compilePureStmt at hcomp
        cases ht : compilePureStmts cenv tStmts with
        | none => rw [ht] at hcomp; cases hcomp
        | some tEnv =>
            cases he : compilePureStmts cenv eStmts with
            | none => rw [ht, he] at hcomp; cases hcomp
            | some eEnv =>
                rw [ht, he] at hcomp
                simp only [Option.some.injEq] at hcomp; subst hcomp
                have ⟨htm, htag⟩ := compilePureStmts_sound b64 tStmts cenv tEnv env m ht hag
                have ⟨hem, heag⟩ := compilePureStmts_sound b64 eStmts cenv eEnv env m he hag
                refine ⟨by simp only [evalMemStmt, htm, hem, NobleMemSem.condMem_same], fun v => ?_⟩
                simp only [lookupByteExpr, evalMemStmt, lookupMemEnv]
                cases Nat.beq dst v
                · exact hag v
                · simp only [evalByteExpr,
                    compileOperand_sound b64 cenv env condOp hag,
                    compileOperand_sound b64 tEnv _ tYield htag,
                    compileOperand_sound b64 eEnv _ eYield heag]
    | .bufLoadU8 _ _ _ | .bufStoreU8 _ _ _ | .bufLoad _ _ _ | .bufStore _ _ _
    | .sliceLoadU8 _ _ _ _ | .sliceStoreU8 _ _ _ _ | .sliceLoad _ _ _ _ | .sliceStore _ _ _ _
    | .iteMulti _ _ _ _ _ _ | .forLoop _ _ _ _ _ _ _ =>
        simp [compilePureStmt] at hcomp

  private theorem compilePureStmts_sound (b64 : BitVec 64) (ss : List MemStmt)
      (cenv cenv' : List (Nat × ByteExpr)) (env : MemEnv) (m : Mem)
      (hcomp : compilePureStmts cenv ss = some cenv')
      (hag : ∀ v, evalByteExpr b64 (lookupByteExpr cenv v) = lookupMemEnv env v) :
      (evalMemStmts { env := env, mem := m } ss).mem = m ∧
      (∀ v, evalByteExpr b64 (lookupByteExpr cenv' v) =
            lookupMemEnv (evalMemStmts { env := env, mem := m } ss).env v) := by
    match ss with
    | [] =>
        simp only [compilePureStmts, Option.some.injEq] at hcomp; subst hcomp
        exact ⟨rfl, hag⟩
    | s :: rest =>
        unfold compilePureStmts at hcomp
        cases hs : compilePureStmt cenv s with
        | none => rw [hs] at hcomp; cases hcomp
        | some mid =>
            rw [hs] at hcomp
            have ⟨hsm, hsag⟩ := compilePureStmt_sound b64 s cenv mid env m hs hag
            have hst : evalMemStmt { env := env, mem := m } s =
                { env := (evalMemStmt { env := env, mem := m } s).env, mem := m } := by
              cases h : evalMemStmt { env := env, mem := m } s; simp [h] at hsm ⊢; exact hsm
            have ⟨hrm, hrag⟩ := compilePureStmts_sound b64 rest mid cenv'
              (evalMemStmt { env := env, mem := m } s).env m hcomp hsag
            refine ⟨by simp only [evalMemStmts]; rw [hst]; exact hrm,
                    fun v => by simp only [evalMemStmts]; rw [hst]; exact hrag v⟩
end

/-- Compile a `ByteClassScannerSpec` into a single lookup-free `ByteExpr` once (outside the
256-byte check loop). -/
private def compileScannerExpr (spec : ByteClassScannerSpec) : Option ByteExpr :=
  let preEnv := scannerPreEnv spec
  let baseCEnv : List (Nat × ByteExpr) :=
    (spec.byteVar, .byte) :: preEnv.map (fun kv => (kv.1, .imm kv.2))
  match compilePureStmts baseCEnv spec.predStmts with
  | none => none
  | some cenv' =>
      match spec.accUpdate with
      | .addDelta predOp => some (compileOperand cenv' predOp)
      | .iteInc condOp => some (.ite (compileOperand cenv' condOp) (.imm 1#64) (.imm 0#64))

private theorem lookupByteExpr_map_imm (b64 : BitVec 64) (env : MemEnv) (v : Nat) :
    evalByteExpr b64 (lookupByteExpr (env.map fun kv => (kv.1, .imm kv.2)) v) =
      lookupMemEnv env v := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
      simp only [List.map, lookupByteExpr, lookupMemEnv]
      cases Nat.beq kv.1 v
      · exact ih
      · rfl

private theorem compileScannerExpr_sound {spec : ByteClassScannerSpec} {expr : ByteExpr}
    (hcomp : compileScannerExpr spec = some expr) (b : BitVec 8) :
    evalByteExpr (BitVec.zeroExtend 64 b) expr = evalScannerByteDelta spec b := by
  unfold compileScannerExpr at hcomp
  dsimp only at hcomp
  cases hs : compilePureStmts ((spec.byteVar, .byte) :: (scannerPreEnv spec).map fun kv => (kv.1, .imm kv.2))
      spec.predStmts with
  | none => rw [hs] at hcomp; cases hcomp
  | some cenv' =>
      rw [hs] at hcomp
      have hag0 : ∀ v, evalByteExpr (BitVec.zeroExtend 64 b)
          (lookupByteExpr ((spec.byteVar, .byte) :: (scannerPreEnv spec).map fun kv => (kv.1, .imm kv.2)) v) =
          lookupMemEnv ((spec.byteVar, BitVec.zeroExtend 64 b) :: scannerPreEnv spec) v := by
        intro v
        simp only [lookupByteExpr, lookupMemEnv]
        cases Nat.beq spec.byteVar v
        · exact lookupByteExpr_map_imm _ _ v
        · rfl
      have ⟨_, hag⟩ := compilePureStmts_sound (BitVec.zeroExtend 64 b) spec.predStmts
        _ cenv' ((spec.byteVar, BitVec.zeroExtend 64 b) :: scannerPreEnv spec) emptyMem hs hag0
      unfold evalScannerByteDelta evalScannerByteDeltaWithPre
      cases hu : spec.accUpdate with
      | addDelta predOp =>
          rw [hu] at hcomp; simp only [Option.some.injEq] at hcomp; subst hcomp
          exact compileOperand_sound _ cenv' _ predOp hag
      | iteInc condOp =>
          rw [hu] at hcomp; simp only [Option.some.injEq] at hcomp; subst hcomp
          simp only [evalByteExpr, compileOperand_sound _ cenv' _ condOp hag]
          cases (evalMemOperand (evalMemStmts { env := (spec.byteVar, BitVec.zeroExtend 64 b) :: scannerPreEnv spec, mem := emptyMem } spec.predStmts).env condOp != 0#64) <;> rfl

/-- Binary-tree check over all `2^depth` integers `[lo, lo + 2^depth)` (recursion depth = 8 for 256,
depth = 6 for 64; keeps pure-kernel `decide` well below default `maxRecDepth`!). -/
def allNatTree (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => f lo
  | d + 1 => allNatTree f lo d && allNatTree f (lo + 2 ^ d) d

private theorem allNatTree_sound {f : Nat → Bool} :
    ∀ (d lo : Nat), allNatTree f lo d = true →
      ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true := by
  intro d
  induction d with
  | zero =>
      intro lo h k hlo hhi
      have hk : k = lo := by omega
      subst hk; exact h
  | succ m ih =>
      intro lo h k hlo hhi
      simp only [allNatTree, Bool.and_eq_true] at h
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      by_cases hlt : k < lo + 2 ^ m
      · exact ih lo h.1 k hlo hlt
      · exact ih (lo + 2 ^ m) h.2 k (by omega) (by omega)

/-- Fast compiled byte-set representation avoiding `Nat.lor` on 64-bit integers inside the Lean
kernel (eliminates `O(64)` bit-by-bit kernel recursion per OR!). -/
private inductive ByteSet where
  | list   (cs : List Nat)
  | mask64 (m : BitVec 64)

private def ByteSet.mem (s : ByteSet) (k : Nat) : Bool :=
  match s with
  | .list cs => cs.contains k
  | .mask64 m => m.toNat.testBit k

/-- Strictly-$O(n)$ abstract value for single-pass Noble SSA byte-class compilation.
Every statement forces its inputs via constructor pattern match and produces a self-contained
`ByteVal` with ZERO references to prior environments (completely eliminating call-by-name kernel
exponential blowup on 13+ statement equality trees!). -/
private inductive ByteVal where
  | byte   : ByteVal
  | imm    (v : BitVec 64) : ByteVal
  | set    (cs : List Nat) : ByteVal
  | mask64 (m : BitVec 64) : ByteVal
  | shrImm (m : BitVec 64) : ByteVal
  | lt64   : ByteVal

private def evalByteVal (b : BitVec 8) : ByteVal → BitVec 64
  | .byte     => BitVec.zeroExtend 64 b
  | .imm v    => v
  | .set cs   => if cs.contains b.toNat then 1#64 else 0#64
  | .mask64 m => if m.toNat.testBit b.toNat then 1#64 else 0#64
  | .shrImm m => evalMemBinOp .shr m (BitVec.zeroExtend 64 b)
  | .lt64     => evalMemBinOp .lt (BitVec.zeroExtend 64 b) 64#64

private def lookupByteVal : List (Nat × ByteVal) → Nat → Option ByteVal
  | [], _ => none
  | (k, v) :: rest, id => match Nat.beq k id with | true => some v | false => lookupByteVal rest id

private def lookupByteValOp (venv : List (Nat × ByteVal)) : MemOperand → Option ByteVal
  | .imm v => some (.imm v)
  | .var id => lookupByteVal venv id

private def stepByteValBin (op : MemBinOp) (lv rv : ByteVal) : Option ByteVal :=
  match op, lv, rv with
  | .eq, .byte, .imm c | .eq, .imm c, .byte =>
      some (.set (if Nat.blt c.toNat 256 then [c.toNat] else []))
  | .or, .set ls, .set rs => some (.set (ls ++ rs))
  | .lt, .byte, .imm c => if c == 64#64 then some .lt64 else none
  | .shr, .imm m, .byte => some (.shrImm m)
  | .and, .shrImm m, .lt64 | .and, .lt64, .shrImm m => some (.mask64 m)
  | _, _, _ => none

private def compileByteValStmts (venv : List (Nat × ByteVal)) :
    List MemStmt → Option (List (Nat × ByteVal))
  | [] => some venv
  | .bin dst op lhs rhs :: rest =>
      match lookupByteValOp venv lhs, lookupByteValOp venv rhs with
      | some lv, some rv =>
          match stepByteValBin op lv rv with
          | some out => compileByteValStmts ((dst, out) :: venv) rest
          | none => none
      | _, _ => none
  | _ => none

private def compileByteValScanner (spec : ByteClassScannerSpec) : Option ByteSet :=
  let preEnv := scannerPreEnv spec
  let baseVEnv : List (Nat × ByteVal) :=
    (spec.byteVar, .byte) :: preEnv.map (fun kv => (kv.1, .imm kv.2))
  match compileByteValStmts baseVEnv spec.predStmts with
  | none => none
  | some venv' =>
      let resOp := match spec.accUpdate with | .addDelta op => op | .iteInc op => op
      match lookupByteValOp venv' resOp with
      | some (.set cs) => some (.list cs)
      | some (.mask64 m) => some (.mask64 m)
      | _ => none

private theorem zext64_toNat_eq (b : BitVec 8) :
    (BitVec.zeroExtend 64 b).toNat = b.toNat := by
  have hb : b.toNat < 256 := b.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by omega)

private theorem testBit_eq_shr_and_one (m k : Nat) :
    ((m >>> k) &&& 1) = (if m.testBit k then 1 else 0) := by
  have hdef : m.testBit k = ((1 &&& (m >>> k)) != 0) := rfl
  rw [hdef, Nat.and_comm 1 (m >>> k), Nat.and_one_is_mod]
  have hmod : (m >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (m >>> k) % 2 with
  | zero => simp
  | succ r =>
      have hr : r = 0 := by omega
      subst hr; simp

private theorem div_pow_mod2_eq_shr_and_one (m k : Nat) :
    (m / 2 ^ k) % 2 = ((m >>> k) &&& 1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private theorem evalBitmaskShift_eq_testBit (m : BitVec 64) (b : BitVec 8) :
    evalMemBinOp .and
      (evalMemBinOp .shr m (BitVec.zeroExtend 64 b))
      (evalMemBinOp .lt (BitVec.zeroExtend 64 b) 64#64) =
    (if m.toNat.testBit b.toNat then 1#64 else 0#64) := by
  have hb_toNat : (BitVec.zeroExtend 64 b).toNat = b.toNat := zext64_toNat_eq b
  have hb_lt : b.toNat < 256 := b.isLt
  have hslt : BitVec.slt (BitVec.zeroExtend 64 b) 64#64 = decide (b.toNat < 64) := by
    rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    rw [hb_toNat]
    have h1 : 2 * b.toNat < 2 ^ 64 := by omega
    have h2 : 2 * (64#64 : BitVec 64).toNat < 2 ^ 64 := by decide
    simp only [h1, h2, ↓reduceIte]
    have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
    rw [h64]
    exact decide_eq_decide.mpr Int.ofNat_lt
  simp only [evalMemBinOp, hslt]
  by_cases hlt : b.toNat < 64
  · simp only [hlt, decide_true, Bool.cond_true]
    have hmask : (BitVec.zeroExtend 64 b &&& 63#64).toNat = b.toNat := by
      rw [BitVec.toNat_and, hb_toNat]
      have h63 : (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 := rfl
      rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    have hshr : (m >>> (BitVec.zeroExtend 64 b &&& 63#64)).toNat =
        m.toNat >>> (BitVec.zeroExtend 64 b &&& 63#64).toNat := rfl
    rw [BitVec.toNat_and, hshr, hmask]
    rw [show (if m.toNat.testBit b.toNat = true then (1#64 : BitVec 64) else 0#64).toNat =
             (if m.toNat.testBit b.toNat = true then 1 else 0) from by
          cases m.toNat.testBit b.toNat <;> rfl]
    exact testBit_eq_shr_and_one m.toNat b.toNat
  · simp only [hlt, decide_false, Bool.cond_false, BitVec.and_zero]
    have hpow : 2 ^ 64 ≤ 2 ^ b.toNat := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt2 : m.toNat < 2 ^ b.toNat := Nat.lt_of_lt_of_le m.isLt hpow
    rw [Nat.testBit_lt_two_pow hlt2]
    rfl

private theorem list_contains_append (ls rs : List Nat) (k : Nat) :
    (ls ++ rs).contains k = (ls.contains k || rs.contains k) := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
      simp only [List.cons_append, List.contains_cons]
      rw [ih, Bool.or_assoc]

private theorem stepByteValBin_sound (b : BitVec 8) {op : MemBinOp} {lv rv out : ByteVal}
    (hs : stepByteValBin op lv rv = some out) :
    evalByteVal b out = evalMemBinOp op (evalByteVal b lv) (evalByteVal b rv) := by
  have hb_toNat : (BitVec.zeroExtend 64 b).toNat = b.toNat := zext64_toNat_eq b
  cases op <;> cases lv <;> cases rv <;> simp only [stepByteValBin] at hs
  case eq.byte.imm c =>
    simp only [Option.some.injEq] at hs; subst hs
    simp only [evalByteVal, evalMemBinOp]
    by_cases hlt : c.toNat < 256
    · have hblt : Nat.blt c.toNat 256 = true := Nat.blt_eq.mpr hlt
      simp only [hblt, ↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false]
      by_cases heq : b.toNat = c.toNat
      · have hbv : BitVec.zeroExtend 64 b = c := BitVec.eq_of_toNat_eq (by rw [hb_toNat, heq])
        simp only [heq, hbv, beq_self_eq_true, Bool.cond_true, ↓reduceIte]
      · have hbv : (BitVec.zeroExtend 64 b == c) = false :=
          beq_false_of_ne (fun h => heq (by rw [← hb_toNat, h]))
        have hnb : (b.toNat == c.toNat) = false := beq_false_of_ne heq
        simp only [hbv, hnb, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
    · have hblt : Nat.blt c.toNat 256 = false := by
        cases h : Nat.blt c.toNat 256
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      have hbv : (BitVec.zeroExtend 64 b == c) = false :=
        beq_false_of_ne (fun h => hlt (by have := congrArg BitVec.toNat h; rw [hb_toNat] at this; have := b.isLt; omega))
      simp only [hblt, Bool.false_eq_true, ↓reduceIte, List.contains_nil, hbv, Bool.cond_false]
  case eq.imm.byte c =>
    simp only [Option.some.injEq] at hs; subst hs
    simp only [evalByteVal, evalMemBinOp]
    by_cases hlt : c.toNat < 256
    · have hblt : Nat.blt c.toNat 256 = true := Nat.blt_eq.mpr hlt
      simp only [hblt, ↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false]
      by_cases heq : b.toNat = c.toNat
      · have hbv : c = BitVec.zeroExtend 64 b := BitVec.eq_of_toNat_eq (by rw [hb_toNat, heq])
        simp only [heq, hbv, beq_self_eq_true, Bool.cond_true, ↓reduceIte]
      · have hbv : (c == BitVec.zeroExtend 64 b) = false :=
          beq_false_of_ne (fun h => heq (by rw [← hb_toNat, h]))
        have hnb : (b.toNat == c.toNat) = false := beq_false_of_ne heq
        simp only [hbv, hnb, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
    · have hblt : Nat.blt c.toNat 256 = false := by
        cases h : Nat.blt c.toNat 256
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      have hbv : (c == BitVec.zeroExtend 64 b) = false :=
        beq_false_of_ne (fun h => hlt (by have := congrArg BitVec.toNat h; rw [hb_toNat] at this; have := b.isLt; omega))
      simp only [hblt, Bool.false_eq_true, ↓reduceIte, List.contains_nil, hbv, Bool.cond_false]
  case or.set.set ls rs =>
    simp only [Option.some.injEq] at hs; subst hs
    simp only [evalByteVal, list_contains_append, evalMemBinOp]
    cases h1 : ls.contains b.toNat <;> cases h2 : rs.contains b.toNat <;>
      simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] <;> rfl
  case lt.byte.imm c =>
    split at hs
    · rename_i hc64
      simp only [beq_iff_eq] at hc64; subst hc64
      simp only [Option.some.injEq] at hs; subst hs
      rfl
    · cases hs
  case shr.imm.byte m =>
    simp only [Option.some.injEq] at hs; subst hs; rfl
  case and.shrImm.lt64 m =>
    simp only [Option.some.injEq] at hs; subst hs
    exact (evalBitmaskShift_eq_testBit m b).symm
  case and.lt64.shrImm m =>
    simp only [Option.some.injEq] at hs; subst hs
    have hcomm : evalMemBinOp .and (evalByteVal b .lt64) (evalByteVal b (.shrImm m)) =
        evalMemBinOp .and (evalByteVal b (.shrImm m)) (evalByteVal b .lt64) := BitVec.and_comm _ _
    rw [hcomm]
    exact (evalBitmaskShift_eq_testBit m b).symm
  all_goals cases hs

private theorem lookupByteValOp_sound (b : BitVec 8) (venv : List (Nat × ByteVal)) (env : MemEnv)
    (op : MemOperand) (bv : ByteVal)
    (hl : lookupByteValOp venv op = some bv)
    (hag : ∀ v bv', lookupByteVal venv v = some bv' → evalByteVal b bv' = lookupMemEnv env v) :
    evalByteVal b bv = evalMemOperand env op := by
  cases op with
  | imm v =>
      simp only [lookupByteValOp, Option.some.injEq] at hl; subst hl; rfl
  | var id =>
      exact hag id bv hl

private theorem compileByteValStmts_sound (b : BitVec 8) (ss : List MemStmt)
    (venv venv' : List (Nat × ByteVal)) (env : MemEnv) (m : Mem)
    (hc : compileByteValStmts venv ss = some venv')
    (hag : ∀ v bv, lookupByteVal venv v = some bv → evalByteVal b bv = lookupMemEnv env v) :
    (evalMemStmts { env := env, mem := m } ss).mem = m ∧
    (∀ v bv, lookupByteVal venv' v = some bv →
      evalByteVal b bv = lookupMemEnv (evalMemStmts { env := env, mem := m } ss).env v) := by
  induction ss generalizing venv env with
  | nil =>
      simp only [compileByteValStmts, Option.some.injEq] at hc; subst hc
      exact ⟨rfl, hag⟩
  | cons s rest ih =>
      cases s with
      | bin dst op lhs rhs =>
          unfold compileByteValStmts at hc
          cases hl : lookupByteValOp venv lhs with
          | none => rw [hl] at hc; cases hc
          | some lv =>
              cases hr : lookupByteValOp venv rhs with
              | none => rw [hl, hr] at hc; cases hc
              | some rv =>
                  rw [hl, hr] at hc
                  dsimp only at hc
                  cases hs : stepByteValBin op lv rv with
                  | none => rw [hs] at hc; cases hc
                  | some out =>
                      rw [hs] at hc
                      have hag' : ∀ v bv, lookupByteVal ((dst, out) :: venv) v = some bv →
                          evalByteVal b bv = lookupMemEnv ((dst, evalMemBinOp op (evalMemOperand env lhs) (evalMemOperand env rhs)) :: env) v := by
                        intro v bv hlv
                        simp only [lookupByteVal, lookupMemEnv] at hlv ⊢
                        cases hbeq : Nat.beq dst v
                        · rw [hbeq] at hlv; exact hag v bv hlv
                        · rw [hbeq] at hlv; simp only [Option.some.injEq] at hlv; subst hlv
                          rw [stepByteValBin_sound b hs,
                              lookupByteValOp_sound b venv env lhs lv hl hag,
                              lookupByteValOp_sound b venv env rhs rv hr hag]
                      exact ih ((dst, out) :: venv)
                        ((dst, evalMemBinOp op (evalMemOperand env lhs) (evalMemOperand env rhs)) :: env)
                        hc hag'
      | _ => simp [compileByteValStmts] at hc

private theorem lookupByteVal_map_imm (b : BitVec 8) (env : MemEnv) (v : Nat) (bv : ByteVal)
    (hl : lookupByteVal (env.map fun kv => (kv.1, .imm kv.2)) v = some bv) :
    evalByteVal b bv = lookupMemEnv env v := by
  induction env with
  | nil => simp [lookupByteVal] at hl
  | cons kv rest ih =>
      simp only [List.map, lookupByteVal, lookupMemEnv] at hl ⊢
      cases hbeq : Nat.beq kv.1 v
      · rw [hbeq] at hl; exact ih hl
      · rw [hbeq] at hl; simp only [Option.some.injEq] at hl; subst hl; rfl

private theorem compileByteValScanner_sound {spec : ByteClassScannerSpec} {bs : ByteSet}
    (hc : compileByteValScanner spec = some bs) (b : BitVec 8) :
    evalScannerByteDelta spec b = (if bs.mem b.toNat then 1#64 else 0#64) := by
  unfold compileByteValScanner at hc
  dsimp only at hc
  cases hs : compileByteValStmts
      ((spec.byteVar, .byte) :: (scannerPreEnv spec).map fun kv => (kv.1, .imm kv.2))
      spec.predStmts with
  | none => rw [hs] at hc; cases hc
  | some venv' =>
      rw [hs] at hc
      dsimp only at hc
      have hag0 : ∀ v bv,
          lookupByteVal ((spec.byteVar, .byte) :: (scannerPreEnv spec).map fun kv => (kv.1, .imm kv.2)) v = some bv →
          evalByteVal b bv = lookupMemEnv ((spec.byteVar, BitVec.zeroExtend 64 b) :: scannerPreEnv spec) v := by
        intro v bv hlv
        simp only [lookupByteVal, lookupMemEnv] at hlv ⊢
        cases hbeq : Nat.beq spec.byteVar v
        · rw [hbeq] at hlv; exact lookupByteVal_map_imm b _ v bv hlv
        · rw [hbeq] at hlv; simp only [Option.some.injEq] at hlv; subst hlv; rfl
      have ⟨_, hag⟩ := compileByteValStmts_sound b spec.predStmts _ venv'
        ((spec.byteVar, BitVec.zeroExtend 64 b) :: scannerPreEnv spec) emptyMem hs hag0
      unfold evalScannerByteDelta evalScannerByteDeltaWithPre
      cases hu : spec.accUpdate with
      | addDelta predOp =>
          rw [hu] at hc; dsimp only at hc
          cases hl : lookupByteValOp venv' predOp with
          | none => rw [hl] at hc; cases hc
          | some bv =>
              rw [hl] at hc
              have hval := lookupByteValOp_sound b venv' _ predOp bv hl hag
              cases bv <;> simp only [Option.some.injEq] at hc
              case set cs => subst hc; exact hval.symm
              case mask64 m => subst hc; exact hval.symm
              all_goals cases hc
      | iteInc condOp =>
          rw [hu] at hc; dsimp only at hc
          cases hl : lookupByteValOp venv' condOp with
          | none => rw [hl] at hc; cases hc
          | some bv =>
              rw [hl] at hc
              have hval := lookupByteValOp_sound b venv' _ condOp bv hl hag
              have hite : ∀ x : Bool,
                  (if ((if x = true then (1#64 : BitVec 64) else 0#64) != 0#64) = true then 1#64 else 0#64) =
                  (if x = true then 1#64 else 0#64) := by decide
              cases bv <;> simp only [Option.some.injEq] at hc
              case set cs =>
                subst hc; dsimp only; rw [← hval]
                simp only [evalByteVal, ByteSet.mem]
                exact hite _
              case mask64 m =>
                subst hc; dsimp only; rw [← hval]
                simp only [evalByteVal, ByteSet.mem]
                exact hite _
              all_goals cases hc

/-- Strictly-$O(n)$ conversion of a list of byte indices into a 64-bit `Nat` bitmask using 100%
C++ GMP kernel primitives (`Nat.pow`, `Nat.add` — ZERO `Nat.lor` and ZERO call-by-name duplication!). -/
private def listToMask64 : List Nat → Nat
  | [] => 0
  | c :: rest =>
      if rest.contains c then listToMask64 rest
      else listToMask64 rest + 2 ^ c

private theorem add_two_pow_testBit {m c : Nat} (h0 : (m / 2 ^ c) % 2 = 0) (k : Nat) :
    (m + 2 ^ c).testBit k = (m.testBit k || decide (c = k)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hck : c = k
  · subst hck
    rw [Nat.add_div_right _ (Nat.two_pow_pos c)]
    simp only [decide_true, Bool.or_true, decide_eq_true_eq]
    omega
  · simp only [hck, decide_false, Bool.or_false]
    by_cases hlt : k < c
    · obtain ⟨d, rfl⟩ : ∃ d, c = k + (d + 1) := ⟨c - k - 1, by omega⟩
      have hpow : 2 ^ (k + (d + 1)) = 2 ^ k * (2 ^ d * 2) := by rw [Nat.pow_add, Nat.pow_succ]
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      have hmod : (m / 2 ^ k + 2 ^ d * 2) % 2 = (m / 2 ^ k) % 2 := by omega
      rw [hmod]
    · obtain ⟨d, rfl⟩ : ∃ d, k = c + (d + 1) := ⟨k - c - 1, by omega⟩
      have hpow : 2 ^ (c + (d + 1)) = 2 ^ c * (2 * 2 ^ d) := by
        rw [Nat.pow_add, Nat.pow_succ]; exact congrArg (2 ^ c * ·) (Nat.mul_comm _ 2)
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_right _ (Nat.two_pow_pos c)]
      have hdiv2 : (m / 2 ^ c + 1) / 2 = (m / 2 ^ c) / 2 := by omega
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv2]

private theorem listToMask64_testBit (cs : List Nat) (k : Nat) :
    (listToMask64 cs).testBit k = cs.contains k := by
  induction cs generalizing k with
  | nil => simp [listToMask64]
  | cons c rest ih =>
      simp only [listToMask64, List.contains_cons]
      cases hmem : rest.contains c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htb0 : (listToMask64 rest).testBit c = false := by rw [ih c, hmem]
        have h0 : (listToMask64 rest / 2 ^ c) % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb0; omega
        rw [add_two_pow_testBit h0 k, ih k, Bool.or_comm]
        congr 1
        by_cases hck : c = k
        · subst hck; simp
        · have hne : (k == c) = false := beq_false_of_ne (fun h => hck h.symm)
          simp [hck, hne]
      · simp only [↓reduceIte, ih k]
        by_cases hck : c = k
        · subst hck; simp only [beq_self_eq_true, Bool.true_or, hmem]
        · have hne : (k == c) = false := beq_false_of_ne (fun h => hck h.symm)
          simp only [hne, Bool.false_or]

/-- Fast pure-kernel check that extracted AVX2 LUT/mask parameters `p` match extracted Noble SSA
scanner `spec` on ALL 256 possible byte values (`0x00..0xFF`):
- Fast path (`compileByteValScanner = some bs`): strictly-$O(|SSA|)$ single-pass compilation
  (ZERO call-by-name duplication, ZERO `Nat.lor`) + 1 `Nat.beq` + 64-entry LUT check —
  discharges ANY equality-tree or bitmask-shift scanner in `< 50 ms`!
- General fallback (`compileByteValScanner = none`): full 256-byte `evalByteExprNat` tree check. -/
def avx2ParamsMatchScanner (p : Avx2NibbleLutParams) (spec : ByteClassScannerSpec) : Bool :=
  let lo0  := (lutLoByte p 0).toNat;  let lo1  := (lutLoByte p 1).toNat
  let lo2  := (lutLoByte p 2).toNat;  let lo3  := (lutLoByte p 3).toNat
  let lo4  := (lutLoByte p 4).toNat;  let lo5  := (lutLoByte p 5).toNat
  let lo6  := (lutLoByte p 6).toNat;  let lo7  := (lutLoByte p 7).toNat
  let lo8  := (lutLoByte p 8).toNat;  let lo9  := (lutLoByte p 9).toNat
  let lo10 := (lutLoByte p 10).toNat; let lo11 := (lutLoByte p 11).toNat
  let lo12 := (lutLoByte p 12).toNat; let lo13 := (lutLoByte p 13).toNat
  let lo14 := (lutLoByte p 14).toNat; let lo15 := (lutLoByte p 15).toNat
  let hi0  := (lutHiByte p 0).toNat;  let hi1  := (lutHiByte p 1).toNat
  let hi2  := (lutHiByte p 2).toNat;  let hi3  := (lutHiByte p 3).toNat
  let smNat := p.scalarMask64.toNat
  let getLo (i : Nat) : Nat :=
    match i with
    | 0 => lo0 | 1 => lo1 | 2 => lo2 | 3 => lo3
    | 4 => lo4 | 5 => lo5 | 6 => lo6 | 7 => lo7
    | 8 => lo8 | 9 => lo9 | 10 => lo10 | 11 => lo11
    | 12 => lo12 | 13 => lo13 | 14 => lo14 | _ => lo15
  let getHi (i : Nat) : Nat :=
    match i with
    | 0 => hi0 | 1 => hi1 | 2 => hi2 | _ => hi3
  match compileByteValScanner spec with
  | some (.mask64 m) =>
      Nat.beq m.toNat smNat &&
      allNatTree (fun k =>
        let expected : Nat := if Nat.beq (Nat.land (getLo (k % 16)) (getHi (k / 16))) 0 then 0 else 1
        let sm : Nat := (smNat / 2 ^ k) % 2
        Nat.beq sm expected) 0 6
  | some (.list cs) =>
      Nat.beq (listToMask64 cs) smNat &&
      allNatTree (fun k =>
        let expected : Nat := if Nat.beq (Nat.land (getLo (k % 16)) (getHi (k / 16))) 0 then 0 else 1
        let sm : Nat := (smNat / 2 ^ k) % 2
        Nat.beq sm expected) 0 6
  | none =>
      match compileScannerExpr spec with
      | none => false
      | some expr =>
          let okLow64 := allNatTree (fun k =>
            let expected : Nat := if Nat.beq (Nat.land (getLo (k % 16)) (getHi (k / 16))) 0 then 0 else 1
            let sm : Nat := (smNat / 2 ^ k) % 2
            Nat.beq (evalByteExprNat k expr) expected && Nat.beq sm expected) 0 6
          let okHigh192 :=
            allNatTree (fun k => Nat.beq (evalByteExprNat k expr) 0) 64 6 &&
            allNatTree (fun k => Nat.beq (evalByteExprNat k expr) 0) 128 7
          okLow64 && okHigh192

private theorem avx2ParamsMatchScanner_sound {p : Avx2NibbleLutParams} {spec : ByteClassScannerSpec}
    (h : avx2ParamsMatchScanner p spec = true) (b : BitVec 8) :
    evalScannerByteDelta spec b = (if lutMatchByte p b then 1#64 else 0#64) ∧
    scalarTailVal p.scalarMask64 b = (if lutMatchByte p b then 1#64 else 0#64) := by
  unfold avx2ParamsMatchScanner at h
  dsimp only at h
  have hlo_eq : (b &&& 0x0F#8).toNat = b.toNat % 16 := by
    have : ∀ x : BitVec 8, (x &&& 0x0F#8).toNat = x.toNat % 16 := by decide
    exact this b
  have hhi_eq : (b >>> 4).toNat = b.toNat / 16 := by
    have : ∀ x : BitVec 8, (x >>> 4).toNat = x.toNat / 16 := by decide
    exact this b
  have hlo_match : (match b.toNat % 16 with
      | 0 => (lutLoByte p 0).toNat | 1 => (lutLoByte p 1).toNat | 2 => (lutLoByte p 2).toNat | 3 => (lutLoByte p 3).toNat
      | 4 => (lutLoByte p 4).toNat | 5 => (lutLoByte p 5).toNat | 6 => (lutLoByte p 6).toNat | 7 => (lutLoByte p 7).toNat
      | 8 => (lutLoByte p 8).toNat | 9 => (lutLoByte p 9).toNat | 10 => (lutLoByte p 10).toNat | 11 => (lutLoByte p 11).toNat
      | 12 => (lutLoByte p 12).toNat | 13 => (lutLoByte p 13).toNat | 14 => (lutLoByte p 14).toNat | _ => (lutLoByte p 15).toNat) =
      (lutLoByte p (b &&& 0x0F#8).toNat).toNat := by
    rw [hlo_eq]
    have hmod : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
    rcases (show b.toNat % 16 = 0 ∨ b.toNat % 16 = 1 ∨ b.toNat % 16 = 2 ∨ b.toNat % 16 = 3 ∨
                 b.toNat % 16 = 4 ∨ b.toNat % 16 = 5 ∨ b.toNat % 16 = 6 ∨ b.toNat % 16 = 7 ∨
                 b.toNat % 16 = 8 ∨ b.toNat % 16 = 9 ∨ b.toNat % 16 = 10 ∨ b.toNat % 16 = 11 ∨
                 b.toNat % 16 = 12 ∨ b.toNat % 16 = 13 ∨ b.toNat % 16 = 14 ∨ b.toNat % 16 = 15 by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have hexp_eq : (if Nat.beq (Nat.land (lutLoByte p (b &&& 0x0F#8).toNat).toNat (lutHiByte p (b >>> 4).toNat).toNat) 0 then 0 else 1) =
      (if lutMatchByte p b then 1#64 else 0#64).toNat := by
    have hand : Nat.land (lutLoByte p (b &&& 0x0F#8).toNat).toNat (lutHiByte p (b >>> 4).toNat).toNat =
        (lutLoByte p (b &&& 0x0F#8).toNat &&& lutHiByte p (b >>> 4).toNat).toNat :=
      (BitVec.toNat_and _ _).symm
    rw [hand]
    unfold lutMatchByte
    by_cases hz : (lutLoByte p (b &&& 0x0F#8).toNat &&& lutHiByte p (b >>> 4).toNat) = 0#8
    · simp only [hz, BitVec.toNat_ofNat, beq_self_eq_true, Bool.not_true]; rfl
    · have hne : Nat.beq (lutLoByte p (b &&& 0x0F#8).toNat &&& lutHiByte p (b >>> 4).toNat).toNat 0 = false :=
        beq_false_of_ne (fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hbe : ((lutLoByte p (b &&& 0x0F#8).toNat &&& lutHiByte p (b >>> 4).toNat) == 0#8) = false :=
        beq_false_of_ne hz
      simp only [hne, hbe, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; rfl
  have hlow_finish :
      ∀ (heval_mask : evalScannerByteDelta spec b =
          (if p.scalarMask64.toNat.testBit b.toNat then 1#64 else 0#64)),
      allNatTree (fun k =>
        let expected : Nat := if Nat.beq (Nat.land
          (match k % 16 with
            | 0 => (lutLoByte p 0).toNat | 1 => (lutLoByte p 1).toNat | 2 => (lutLoByte p 2).toNat | 3 => (lutLoByte p 3).toNat
            | 4 => (lutLoByte p 4).toNat | 5 => (lutLoByte p 5).toNat | 6 => (lutLoByte p 6).toNat | 7 => (lutLoByte p 7).toNat
            | 8 => (lutLoByte p 8).toNat | 9 => (lutLoByte p 9).toNat | 10 => (lutLoByte p 10).toNat | 11 => (lutLoByte p 11).toNat
            | 12 => (lutLoByte p 12).toNat | 13 => (lutLoByte p 13).toNat | 14 => (lutLoByte p 14).toNat | _ => (lutLoByte p 15).toNat)
          (match k / 16 with
            | 0 => (lutHiByte p 0).toNat | 1 => (lutHiByte p 1).toNat | 2 => (lutHiByte p 2).toNat | _ => (lutHiByte p 3).toNat)) 0 then 0 else 1
        Nat.beq ((p.scalarMask64.toNat / 2 ^ k) % 2) expected) 0 6 = true →
      evalScannerByteDelta spec b = (if lutMatchByte p b then 1#64 else 0#64) ∧
      scalarTailVal p.scalarMask64 b = (if lutMatchByte p b then 1#64 else 0#64) := by
    intro heval_mask hLow
    by_cases hlt64 : b.toNat < 64
    · have hhi_match : (match b.toNat / 16 with
          | 0 => (lutHiByte p 0).toNat | 1 => (lutHiByte p 1).toNat | 2 => (lutHiByte p 2).toNat | _ => (lutHiByte p 3).toNat) =
          (lutHiByte p (b >>> 4).toNat).toNat := by
        rw [hhi_eq]
        rcases (show b.toNat / 16 = 0 ∨ b.toNat / 16 = 1 ∨ b.toNat / 16 = 2 ∨ b.toNat / 16 = 3 by omega)
          with h | h | h | h <;> simp [h]
      have hchk := Nat.eq_of_beq_eq_true (allNatTree_sound 6 0 hLow b.toNat (Nat.zero_le _) hlt64)
      simp only [hlo_match, hhi_match, hexp_eq, div_pow_mod2_eq_shr_and_one] at hchk
      have hult : BitVec.ult b 64#8 = true := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
      have htail : scalarTailVal p.scalarMask64 b = (if lutMatchByte p b then 1#64 else 0#64) := by
        apply BitVec.eq_of_toNat_eq
        unfold scalarTailVal
        simp only [hult, ↓reduceIte, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        exact hchk
      have hsm_tb : (if p.scalarMask64.toNat.testBit b.toNat then 1#64 else 0#64) =
          (if lutMatchByte p b then 1#64 else 0#64) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (if p.scalarMask64.toNat.testBit b.toNat then 1#64 else 0#64).toNat =
                 (if p.scalarMask64.toNat.testBit b.toNat then 1 else 0) from by
              cases p.scalarMask64.toNat.testBit b.toNat <;> rfl]
        rw [← testBit_eq_shr_and_one]
        exact hchk
      exact ⟨by rw [heval_mask, hsm_tb], htail⟩
    · have hge4 : ¬ ((b >>> 4).toNat < 4) := by rw [hhi_eq]; omega
      have hlut0 : lutMatchByte p b = false := by
        simp only [lutMatchByte, lutHiByte, hge4, ↓reduceIte, BitVec.and_zero, beq_self_eq_true, Bool.not_true]
      have hult0 : BitVec.ult b 64#8 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
      have hpow : 2 ^ 64 ≤ 2 ^ b.toNat := Nat.pow_le_pow_right (by omega) (by omega)
      have htb0 : p.scalarMask64.toNat.testBit b.toNat = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p.scalarMask64.isLt hpow)
      rw [hlut0]
      exact ⟨by rw [heval_mask, htb0], by simp [scalarTailVal, hult0]⟩
  cases hbs : compileByteValScanner spec with
  | some bs =>
      cases bs with
      | mask64 m =>
          rw [hbs] at h
          simp only [Bool.and_eq_true] at h
          have hmEq : m.toNat = p.scalarMask64.toNat := Nat.eq_of_beq_eq_true h.1
          have heval_mask : evalScannerByteDelta spec b =
              (if p.scalarMask64.toNat.testBit b.toNat then 1#64 else 0#64) := by
            rw [compileByteValScanner_sound hbs b]
            simp only [ByteSet.mem, hmEq]
          exact hlow_finish heval_mask h.2
      | list cs =>
          rw [hbs] at h
          simp only [Bool.and_eq_true] at h
          have hmEq : listToMask64 cs = p.scalarMask64.toNat := Nat.eq_of_beq_eq_true h.1
          have heval_mask : evalScannerByteDelta spec b =
              (if p.scalarMask64.toNat.testBit b.toNat then 1#64 else 0#64) := by
            rw [compileByteValScanner_sound hbs b]
            simp only [ByteSet.mem, ← listToMask64_testBit, hmEq]
          exact hlow_finish heval_mask h.2
  | none =>
      rw [hbs] at h
      cases hcomp : compileScannerExpr spec with
      | none => rw [hcomp] at h; cases h
      | some expr =>
          rw [hcomp] at h
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨hLow, hMid, hTop⟩
          have hexpr_nat : (evalScannerByteDelta spec b).toNat = evalByteExprNat b.toNat expr := by
            rw [← compileScannerExpr_sound hcomp b, evalByteExprNat_sound b expr]
          by_cases hlt64 : b.toNat < 64
          · have hchk := allNatTree_sound 6 0 hLow b.toNat (Nat.zero_le _) hlt64
            simp only [Bool.and_eq_true] at hchk
            have hhi_match : (match b.toNat / 16 with
                | 0 => (lutHiByte p 0).toNat | 1 => (lutHiByte p 1).toNat | 2 => (lutHiByte p 2).toNat | _ => (lutHiByte p 3).toNat) =
                (lutHiByte p (b >>> 4).toNat).toNat := by
              rw [hhi_eq]
              rcases (show b.toNat / 16 = 0 ∨ b.toNat / 16 = 1 ∨ b.toNat / 16 = 2 ∨ b.toNat / 16 = 3 by omega)
                with h | h | h | h <;> simp [h]
            have hchk1 := Nat.eq_of_beq_eq_true hchk.1
            have hchk2 := Nat.eq_of_beq_eq_true hchk.2
            simp only [hlo_match, hhi_match, hexp_eq] at hchk1 hchk2
            rw [div_pow_mod2_eq_shr_and_one] at hchk2
            have hult : BitVec.ult b 64#8 = true := by
              simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
            refine ⟨BitVec.eq_of_toNat_eq (by rw [hexpr_nat]; exact hchk1),
                    BitVec.eq_of_toNat_eq ?_⟩
            unfold scalarTailVal
            simp only [hult, ↓reduceIte, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
            exact hchk2
          · have hge4 : ¬ ((b >>> 4).toNat < 4) := by rw [hhi_eq]; omega
            have hlut0 : lutMatchByte p b = false := by
              simp only [lutMatchByte, lutHiByte, hge4, ↓reduceIte, BitVec.and_zero, beq_self_eq_true, Bool.not_true]
            have hult0 : BitVec.ult b 64#8 = false := by
              simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
            have hdelta0 : evalByteExprNat b.toNat expr = 0 := by
              by_cases hlt128 : b.toNat < 128
              · exact Nat.eq_of_beq_eq_true (allNatTree_sound 6 64 hMid b.toNat (by omega) hlt128)
              · exact Nat.eq_of_beq_eq_true (allNatTree_sound 7 128 hTop b.toNat (by omega) b.isLt)
            rw [hlut0]
            refine ⟨BitVec.eq_of_toNat_eq (by rw [hexpr_nat]; simpa using hdelta0),
                    by simp [scalarTailVal, hult0]⟩

/-- Single unified decidable BTV certificate validator checking:
1. `bytes` matches the exact verified 231-byte standalone PIC AVX2 template (fail-closed on ANY 1-bit deviation outside the 4 LUT/mask immediates!),
2. `prog` is a valid Noble SSA counted byte-class scanner (equality-tree, bitmask-shift, or `if/else`),
3. The AVX2 2-nibble `vpshufb` LUT, the 64-bit scalar tail bitmask, and the Noble SSA loop body agree bit-for-bit on ALL 256 byte values `0x00..0xFF`! -/
def validateAvx2BtvMatch (bytes : List UInt8) (prog : MemProgram) : Bool :=
  match extractAvx2NibbleLutParams bytes, extractByteClassScanner prog with
  | some p, some spec => avx2ParamsMatchScanner p spec
  | _, _ => false

/-- **Master Parameterized Pure-Kernel AVX2 Translation Validation Theorem (`avx2_nibble_lut_general_unbounded_refines`)**:
Discharges `memAbiRefinesAvx2UnboundedProg bytes prog 8#64 fuelFn` for ANY matching 231-byte
standalone PIC AVX2 binary `bytes` and ANY matching Noble SSA byte-class scanner `prog`
(`∀ init, ∀ ymmInit, ∀ n < 2^62`), with **ZERO `sorryAx` and ZERO `bv_decide` native axioms**
(pure Lean kernel `[propext, Classical.choice, Quot.sound]` ONLY)! -/
theorem avx2_nibble_lut_general_unbounded_refines
    (bytes : List UInt8) (prog : MemProgram) (fuelFn : Nat → Nat)
    (hvalid : validateAvx2BtvMatch bytes prog = true)
    (hfuel : ∀ n : Nat, linearFuel 64 16 n ≤ fuelFn n) :
    memAbiRefinesAvx2UnboundedProg bytes prog 8#64 fuelFn := by
  unfold validateAvx2BtvMatch at hvalid
  cases hexp : extractAvx2NibbleLutParams bytes with
  | none => rw [hexp] at hvalid; simp at hvalid
  | some p =>
      cases hexs : extractByteClassScanner prog with
      | none => rw [hexp, hexs] at hvalid; simp at hvalid
      | some spec =>
          rw [hexp, hexs] at hvalid; dsimp only at hvalid
          have hbytes_eq := extractAvx2NibbleLutParams_sound hexp
          have hall := avx2ParamsMatchScanner_sound hvalid
          intro init ymmInit n hpre
          have hspec := extractByteClassScanner_sound (lutMatchByte p) hexs
            (fun b => (hall b).1) init n hpre.2.1
          rcases avx2_nibble_lut_exec_correct p (fun b => (hall b).2) init ymmInit n hpre with
            ⟨post, hex, hrax, hmem, hfr, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
          have hex_mono : execX86Avx2Abi bytes [(init.rsi, 8#64)] (fuelFn n.toNat)
              { base := init, ymmInit := ymmInit } = some post := by
            rw [hbytes_eq]
            unfold execX86Avx2Abi at hex ⊢
            rw [decodeAvx2Program_buildAvx2NibbleLutBytes p] at hex ⊢
            dsimp only at hex ⊢
            exact execAvx2Loop_fuel_mono (hfuel n.toNat) hex
          refine ⟨post, hex_mono, ?_, ?_, hfr, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
          · rw [hspec, hrax]
          · intro addr; rw [hspec, hmem]

/-- **Single Reusable Pure-Kernel Automated AVX2 BTV Tactic (`avx2_nibble_lut_btv_prove`)**:
Discharges `X86_64Avx2Sem.memAbiRefinesAvx2UnboundedProg <bytes> <prog> 8#64 <fuelFn>`
(or the unfolded `k1_avx2_unbounded_refines` proposition) directly from raw `.text` bytes and
parsed `NobleMemSem.MemProgram` in `< 1s` with **ZERO `sorryAx` and ZERO `bv_decide` axioms**! -/
macro "avx2_nibble_lut_btv_prove" : tactic =>
  `(tactic| (
      refine X86_64Avx2Sem.avx2_nibble_lut_general_unbounded_refines _ _ _ ?_ ?_
      · decide
      · intro n; simp only [X86_64Avx2Sem.avx2LinearFuel, X86_64LoopInv.linearFuel]; omega))

/-! ## 10. Automatic 1-Line Pure-Kernel Proofs for `K1`, `K2`, `K4` & Negative Refutations -/

/-- Exact nibble-LUT & scalar-mask parameters for `K1_resp_wire_ctrl_scan`
(`{10, 13, 36, 42, 43, 45, 58}` = `{'\n', '\r', '$', '*', '+', '-', ':'}`). -/
def k1Avx2Params : Avx2NibbleLutParams := {
  loTblLo64    := 0x0000000200000000#64,
  loTblHi64    := 0x0000030002070000#64,
  hiTblU32     := 0x04020001#32,
  scalarMask64 := 0x04002C1000002400#64
}

/-- Exact Clang 21.1.8 assembled `.text` bytes (231 bytes) of `resp_wire_ctrl_scan_avx2`. -/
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

theorem k1Avx2Bytes_eq_template : k1Avx2Bytes = buildAvx2NibbleLutBytes k1Avx2Params := by decide

def k1Avx2ProgDecoded : List DecodedAvx2Instr := avx2NibbleLutProgDecoded k1Avx2Params

theorem decodeAvx2Program_k1Avx2Bytes :
    decodeAvx2Program k1Avx2Bytes = some k1Avx2ProgDecoded := by
  rw [k1Avx2Bytes_eq_template]
  exact decodeAvx2Program_buildAvx2NibbleLutBytes k1Avx2Params

/-- Exact nibble-LUT & scalar-mask parameters for `K2_resp_sigil_scan`
(`{36, 43, 45, 58}` = `{'$', '+', '-', ':'}`). -/
def k2Avx2Params : Avx2NibbleLutParams := {
  loTblLo64    := 0x0000000400000000#64,
  loTblHi64    := 0x0000040004080000#64,
  hiTblU32     := 0x08040201#32,
  scalarMask64 := 0x0400281000000000#64
}

/-- Standalone 231-byte PIC AVX2 `.text` for `K2_resp_sigil_scan`. -/
def k2Avx2Bytes : List UInt8 := buildAvx2NibbleLutBytes k2Avx2Params

/-- Exact nibble-LUT & scalar-mask parameters for `K4_resp_delim_scan`
(`{10, 13, 32, 36, 42, 58}` = `{'\n', '\r', ' ', '$', '*', ':'}`). -/
def k4Avx2Params : Avx2NibbleLutParams := {
  loTblLo64    := 0x0000000400000004#64,
  loTblHi64    := 0x00000100000D0000#64,
  hiTblU32     := 0x08040201#32,
  scalarMask64 := 0x0400041100002400#64
}

/-- Standalone 231-byte PIC AVX2 `.text` for `K4_resp_delim_scan`. -/
def k4Avx2Bytes : List UInt8 := buildAvx2NibbleLutBytes k4Avx2Params

/-- Unseen 6-byte Noble SSA equality-tree specification for `K4_resp_delim_scan`
(`\n`, `\r`, `' '`, `$`, `*`, `:`). -/
def k4BaseProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 0#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .eq (.var 6) (.imm 10#64),
        .bin 8 .eq (.var 6) (.imm 13#64),
        .bin 9 .eq (.var 6) (.imm 32#64),
        .bin 10 .eq (.var 6) (.imm 36#64),
        .bin 11 .eq (.var 6) (.imm 42#64),
        .bin 12 .eq (.var 6) (.imm 58#64),
        .bin 13 .or (.var 7) (.var 8),
        .bin 14 .or (.var 9) (.var 10),
        .bin 15 .or (.var 11) (.var 12),
        .bin 16 .or (.var 13) (.var 14),
        .bin 17 .or (.var 16) (.var 15),
        .bin 18 .add (.var 5) (.var 17)
      ] [.var 18] [3] maxUnroll,
      .bufStore (.var 1) (.imm 0#64) (.var 3)
    ],
    ret := .var 3 }

/-- Unseen 6-byte Noble SSA bitmask-shift specification for `K4_resp_delim_scan`. -/
def k4FastProg (maxUnroll : Nat := 0) : MemProgram :=
  { stmts := [
      .forLoop 4 (.var 2) [(5, .imm 0#64)] [
        .bufLoadU8 6 (.var 0) (.var 4),
        .bin 7 .lt (.var 6) (.imm 64#64),
        .bin 8 .shr (.imm 0x0400041100002400#64) (.var 6),
        .bin 9 .and (.var 8) (.var 7),
        .bin 10 .add (.var 5) (.var 9)
      ] [.var 10] [3] maxUnroll,
      .bufStore (.var 1) (.imm 0#64) (.var 3)
    ],
    ret := .var 3 }

-- ALL THREE DISTINCT KERNELS (`K1`, `K2`, `K4`), BOTH EQUALITY-TREE SSA AND BITMASK-SHIFT SSA,
-- AUTOMATICALLY DISCHARGED BY THE ONE SHARED PURE-KERNEL TACTIC (`by avx2_nibble_lut_btv_prove`)!

theorem k1_base_avx2_auto_refines :
    memAbiRefinesAvx2UnboundedProg k1Avx2Bytes (k1BaseProg 0) 8#64 (avx2LinearFuel 64 24) := by
  avx2_nibble_lut_btv_prove

theorem k1_fast_avx2_auto_refines :
    memAbiRefinesAvx2UnboundedProg k1Avx2Bytes (k1FastProg 0) 8#64 (avx2LinearFuel 64 24) := by
  avx2_nibble_lut_btv_prove

theorem k2_base_avx2_auto_refines :
    memAbiRefinesAvx2UnboundedProg k2Avx2Bytes (k2BaseProg 0) 8#64 (avx2LinearFuel 64 24) := by
  avx2_nibble_lut_btv_prove

theorem k2_fast_avx2_auto_refines :
    memAbiRefinesAvx2UnboundedProg k2Avx2Bytes (k2FastProg 0) 8#64 (avx2LinearFuel 64 24) := by
  avx2_nibble_lut_btv_prove

theorem k4_base_avx2_auto_refines :
    memAbiRefinesAvx2UnboundedProg k4Avx2Bytes (k4BaseProg 0) 8#64 (avx2LinearFuel 64 24) := by
  avx2_nibble_lut_btv_prove

theorem k4_fast_avx2_auto_refines :
    memAbiRefinesAvx2UnboundedProg k4Avx2Bytes (k4FastProg 0) 8#64 (avx2LinearFuel 64 24) := by
  avx2_nibble_lut_btv_prove

-- Negative Fail-Closed Refutation Theorems (1-bit LUT mutation, wrong kernel, opcode backdoor)

/-- 1-bit mutated K1 binary: flips bit 0 of `loTblLo64` (byte `0x00` falsely matched in AVX2 loop!). -/
def k1MutatedLutParams : Avx2NibbleLutParams := {
  k1Avx2Params with loTblLo64 := k1Avx2Params.loTblLo64 ^^^ 1#64
}

def k1MutatedLutBytes : List UInt8 := buildAvx2NibbleLutBytes k1MutatedLutParams

/-- 1-bit LUT mutation is immediately rejected by `validateAvx2BtvMatch` (fail-closed!). -/
theorem k1_mutated_lut_rejected :
    validateAvx2BtvMatch k1MutatedLutBytes (k1BaseProg 0) = false := by
  decide

/-- Cross-kernel mismatch (`K2` binary against `K1` spec) is rejected by `validateAvx2BtvMatch`. -/
theorem k2_binary_against_k1_spec_rejected :
    validateAvx2BtvMatch k2Avx2Bytes (k1BaseProg 0) = false := by
  decide

/-- Opcode-level 1-byte mutation (replacing byte 0 `0x31` with `0x90` NOP) is rejected by
`extractAvx2NibbleLutParams` (fail-closed!). -/
theorem mutated_opcode_rejected_by_extractor :
    extractAvx2NibbleLutParams (0x90 :: k1Avx2Bytes.tail) = none := by
  decide

/-- Mathematical soundness refutation: `k2Avx2Bytes` (`K2` sigils) CANNOT satisfy
`memAbiRefinesAvx2UnboundedProg` for `k1BaseProg 0` (`K1` controls) under ANY fuel function! -/
theorem k2_binary_refutes_k1_spec (fuelFn : Nat → Nat) :
    ¬ memAbiRefinesAvx2UnboundedProg k2Avx2Bytes (k1BaseProg 0) 8#64 fuelFn := by
  intro href
  let mem0 : Mem := fun _ => 10 -- '\n' is in K1 (count = 1), NOT in K2 (count = 0)!
  let init : MemAbiInitState :=
    defaultMemAbiInit 0x10000000#64 0x20000000#64 1#64 0#64 mem0 [(0x10000000#64, 1#64)]
  have hpre : unboundedPrecond init 1#64 8#64 := by
    refine ⟨rfl, by decide, rfl, by decide, by decide, by decide⟩
  rcases href init (fun _ => 0#256) 1#64 hpre with ⟨post, hex, hrax, _⟩
  have hk2_tail : ∀ x : BitVec 8, scalarTailVal k2Avx2Params.scalarMask64 x =
      (if lutMatchByte k2Avx2Params x then 1#64 else 0#64) := by
    intro x; revert x; decide
  rcases avx2_nibble_lut_exec_correct k2Avx2Params hk2_tail init (fun _ => 0#256) 1#64 hpre with
    ⟨post2, hex2, hrax2, _⟩
  have hdet : post = post2 := by
    have hmax := Nat.le_max_left (fuelFn 1) (linearFuel 64 16 1)
    have hmax2 := Nat.le_max_right (fuelFn 1) (linearFuel 64 16 1)
    unfold k2Avx2Bytes at hex
    unfold execX86Avx2Abi at hex hex2
    rw [decodeAvx2Program_buildAvx2NibbleLutBytes k2Avx2Params] at hex hex2
    dsimp only at hex hex2
    have h1 := execAvx2Loop_fuel_mono hmax hex
    have h2 := execAvx2Loop_fuel_mono hmax2 hex2
    rw [h1] at h2
    exact Option.some.inj h2
  subst hdet
  have h0 : post.rax = 0#64 := by
    rw [hrax2]; decide
  have h1 : (evalMemProgramUnboundedSpec (k1BaseProg 0) init 1#64).1 = 1#64 := by
    decide
  rw [h0, h1] at hrax
  cases hrax

/-! ## 11. Backwards-Compatible `GPU-HW-49A` K1 Theorems & Corollaries -/

/-- Exact 7-byte RESP structural byte predicate (`$`, `+`, `:`, `-`, `*`, `\r`, `\n`). -/
@[simp] def isRespCtrlByte (b : BitVec 8) : Bool :=
  b == 36#8 || b == 43#8 || b == 58#8 || b == 45#8 || b == 42#8 || b == 13#8 || b == 10#8

/-- Count of RESP structural bytes in `[base + start, base + start + len)` (mod 2^64). -/
abbrev countRespRange (mem : Mem) (base : BitVec 64) (start : Nat) (len : Nat) : BitVec 64 :=
  countPredRange isRespCtrlByte mem base start len

theorem countRespRange_add (mem : Mem) (base : BitVec 64) (s a b : Nat) :
    countRespRange mem base s (a + b) =
      countRespRange mem base s a + countRespRange mem base (s + a) b :=
  countPredRange_add isRespCtrlByte mem base s a b

def respLoLut128 : Ymm := loLut128 k1Avx2Params
def respLoLutVec : Ymm := loLutVec k1Avx2Params
def respHiLut128 : Ymm := hiLut128 k1Avx2Params
def respHiLutVec : Ymm := hiLutVec k1Avx2Params

@[simp] def respLoLutByte (lo : Nat) : BitVec 8 := lutLoByte k1Avx2Params lo
@[simp] def respHiLutByte (hi : Nat) : BitVec 8 := lutHiByte k1Avx2Params hi

theorem getLane8_respLoLutVec (j : Nat) (hj : j < 32) :
    getLane8 respLoLutVec j = respLoLutByte (j % 16) :=
  getLane8_loLutVec k1Avx2Params j hj

theorem getLane8_respHiLutVec (j : Nat) (hj : j < 32) :
    getLane8 respHiLutVec j = respHiLutByte (j % 16) :=
  getLane8_hiLutVec k1Avx2Params j hj

theorem resp_nibble_lut_exact (b : BitVec 8) :
    (!(((respLoLutByte (b &&& 0x0F#8).toNat &&& respHiLutByte (b >>> 4).toNat) == 0#8))) =
      isRespCtrlByte b := by
  revert b; decide

theorem resp_scalar_tail_exact (b : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.extractLsb' 0 32 (0x04002C1000002400#64 >>> (b &&& 63#8).toNat) &&&
        (if BitVec.ult b 64#8 then 1#32 else 0#32)) =
    (if isRespCtrlByte b then 1#64 else 0#64) := by
  revert b; decide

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
  have heq : ∀ b : BitVec 8, lutMatchByte k1Avx2Params b = isRespCtrlByte b := resp_nibble_lut_exact
  have h := avx2_chunk32_popcnt_eq_countPredRange k1Avx2Params mem base off
  rw [countPredRange_congr heq] at h
  exact h

/-- **Main Unbounded `∀ n < 2^62` AVX2 + Scalar-Tail Equivalence Theorem (`k1_avx2_unbounded_refines`)**
(100% backwards-compatible signature, now discharged automatically in 1 line by
`avx2_nibble_lut_btv_prove` with ZERO `sorryAx` and ZERO `bv_decide` native axioms!). -/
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
  avx2_nibble_lut_btv_prove

/-- **Unbounded `∀ n < 2^62` 3-Way Cross-Refinement (`k1_avx2_cross_refines_unbounded`)**. -/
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

/-- **Explicit 1 MB (`n = 1,048,576`) AVX2 Cross-Refinement Corollary (`k1_avx2_cross_refines_1mb`)**. -/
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

/-- Explicit boundary-length instantiation covering `n ∈ {0, 1, 31, 32, 33, 63, 64, 1_048_576}`. -/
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

/-- Unified 5-precondition call-contract soundness. -/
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
