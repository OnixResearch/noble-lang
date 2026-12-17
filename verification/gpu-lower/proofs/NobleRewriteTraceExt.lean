import NobleRewriteTraceSem

/-!
# Noble Extended Proof-Carrying Rewrite-Trace Optimizer & Packed-SIMD Rules (`NobleRewriteTraceExt`)

Pure Lean 4.35 formalization (`0 sorryAx`, `0 bv_decide`, `0 native_decide`;
axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) extending
`NobleRewriteTraceSem` (5 base rules) with **24 extended scalar/packed-SIMD rewrite rules
(IDs 101–124)** AND **21 Wave-52 x86-64/AArch64 peephole rules (IDs 201–212, 220–228)**
(total **50 certified rules** across `NobleRewriteTraceSem` + `NobleRewriteTraceExt`,
matching `totalCertifiedRewriteRuleCount = 5 + 24 + 21 = 50`), all wired into executable
sound dispatch passes (`applyExtRewriteStep`, `applyW52X86Pass`, `applyW52A64Pass`,
`applyExtRewritePass`):

- **Scalar Identity & Canonical Zero Idioms (13 rules, IDs 101–113):**
  - `rule101_nop_elim`: `[nop]` -> `[]` (`-1 B`)
  - `rule102_add_zero_elim`: `[addImm r 0]` -> `[]` (`-7 B`)
  - `rule103_sub_zero_elim`: `[subImm r 0]` -> `[]` (`-7 B`)
  - `rule104_or_zero_elim`: `[orImm r 0]` -> `[]` (`-7 B`)
  - `rule105_xor_zero_elim`: `[xorImm r 0]` -> `[]` (`-7 B`)
  - `rule106_shl_zero_elim`: `[shlImm8 r 0]` -> `[]` (`-4 B`)
  - `rule107_shr_zero_elim`: `[shrImm8 r 0]` -> `[]` (`-4 B`)
  - `rule108_xor_self_zero`: `[xorRR r r]` -> `[movZero r]` (canonical zero idiom, `≤ 3 B`)
  - `rule109_sub_self_zero`: `[subRR r r]` -> `[movZero r]` (canonical zero idiom, `≤ 3 B`)
  - `rule110_and_self_elim`: `[andRR r r]` -> `[]` (`-3 B`)
  - `rule111_or_self_elim`: `[orRR r r]` -> `[]` (`-3 B`)
  - `rule112_and_zero_elim`: `[andImm r 0]` -> `[movZero r]` (`-4 to -5 B`)
  - `rule113_mov_imm_zero_canon`: `[movImm64 r 0]` -> `[movZero r]` (`-7 to -8 B`)
- **Scalar Shift, Rotate, Involution & Constant Fusion (6 rules, IDs 114–119):**
  - `rule114_shl_fuse`: `[shlImm8 r c1, shlImm8 r c2]` (`c1 + c2 < 64`) -> `[shlImm8 r (c1 + c2)]` (`-4 B`)
  - `rule115_shr_fuse`: `[shrImm8 r c1, shrImm8 r c2]` (`c1 + c2 < 64`) -> `[shrImm8 r (c1 + c2)]` (`-4 B`)
  - `rule116_rol64_fuse`: `[rol64 r c1, rol64 r c2]` -> `[rol64 r ((c1 + c2) % 64)]` (`-4 B`)
  - `rule117_double_not_cancel`: `[notR r, notR r]` -> `[]` (`-6 B`)
  - `rule118_add_imm_fuse`: `[addImm r c1, addImm r c2]` -> `[addImm r (c1 + c2)]` (`-7 B`)
  - `rule119_xor_imm_fuse`: `[xorImm r c1, xorImm r c2]` -> `[xorImm r (c1 ^^^ c2)]` (`-7 B`)
- **Packed 128-bit SIMD (4×32-bit & 2×64-bit) Lane Rules (5 rules, IDs 120–124):**
  - `rule120_v_xor_self_zero`: `[vXorRR v v]` -> `[vZero v]` (`-1 B`)
  - `rule121_v_rol32x4_fuse`: `[vRol32x4 v c1, vRol32x4 v c2]` -> `[vRol32x4 v ((c1 + c2) % 32)]` (`-7 B`, 7-byte EVEX `VPROLD`)
  - `rule122_v_rol64x2_fuse`: `[vRol64x2 v c1, vRol64x2 v c2]` -> `[vRol64x2 v ((c1 + c2) % 64)]` (`-7 B`, 7-byte EVEX `VPROLQ`)
  - `rule123_v_and_self_elim`: `[vAndRR v v]` -> `[]` (`-4 B`)
  - `rule124_v_or_self_elim`: `[vOrRR v v]` -> `[]` (`-4 B`)

Reuses all core types from `X86_64RegAllocSem`, `X86_64ScalarSuperoptSem`, `NobleNativeExt`,
and `NobleRewriteTraceSem` (ZERO duplicate core types; passes `lean-core-uniqueness`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace NobleRewriteTraceExt

open X86_64RegAllocSem (Gpr RegFile Mem X86Flags CondCode AluOp ShiftOp
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  readMem64Le_writeMem64Le_eq writeMem64Le_outside readMem64Le_writeMem64Le_disjoint
  evalAluOp evalShiftOp evalCond flagsOfSub flagsOfTest applyRel32 u32ToLeBytes)
open X86_64ScalarSuperoptSem (W)
open NobleNativeExt (bswap64 rol64)
open NobleRewriteTrace (LeakEvent Taint allGprs updateTaint
  rwRexW rwModRmRR rwCondOpcode agreeExcept RewriteSideCond
  RewriteTraceStep RewriteTrace remapIndex)

/-! ============================================================================
    SECTION 1: Packed 4×32-bit / 2×64-bit SIMD Semantics & Extended Instruction Set
    ============================================================================ -/

/-- Packed 128-bit vector register identifier (`v0..v3`). -/
inductive VReg where
  | v0 | v1 | v2 | v3
  deriving DecidableEq, Repr

def allVRegs : List VReg := [.v0, .v1, .v2, .v3]

private theorem mem_allVRegs (v : VReg) : v ∈ allVRegs := by
  cases v <;> decide

def VReg.enc : VReg → UInt8
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

/-- Explicit 128-bit packed SIMD register modeled as four 32-bit lanes `(l0, l1, l2, l3)`
    with exact 2×64-bit lane projections `(lo64 = l1 ++ l0, hi64 = l3 ++ l2)`. -/
structure Vec128 where
  l0 : BitVec 32
  l1 : BitVec 32
  l2 : BitVec 32
  l3 : BitVec 32
  deriving DecidableEq, Repr

abbrev VRegFile := VReg → Vec128

def updateVReg (vr : VRegFile) (dst : VReg) (val : Vec128) : VRegFile :=
  fun r => if r == dst then val else vr r

private theorem updateVReg_eq (vr : VRegFile) (dst : VReg) (val : Vec128) :
    updateVReg vr dst val dst = val := by simp [updateVReg]

private theorem updateVReg_ne (vr : VRegFile) {dst r : VReg} (val : Vec128) (h : r ≠ dst) :
    updateVReg vr dst val r = vr r := by simp [updateVReg, beq_false_of_ne h]

private theorem updateVReg_overwrite (vr : VRegFile) (dst : VReg) (v1 v2 : Vec128) :
    updateVReg (updateVReg vr dst v1) dst v2 = updateVReg vr dst v2 := by
  funext g
  by_cases h : g = dst
  · subst h; simp [updateVReg_eq]
  · rw [updateVReg_ne _ _ h, updateVReg_ne _ _ h, updateVReg_ne _ _ h]

private theorem updateVReg_self (vr : VRegFile) (dst : VReg) :
    updateVReg vr dst (vr dst) = vr := by
  funext g
  by_cases h : g = dst
  · subst h; simp [updateVReg_eq]
  · rw [updateVReg_ne _ _ h]

def v128Zero : Vec128 :=
  { l0 := 0#32, l1 := 0#32, l2 := 0#32, l3 := 0#32 }

def v128Xor (a b : Vec128) : Vec128 :=
  { l0 := a.l0 ^^^ b.l0, l1 := a.l1 ^^^ b.l1, l2 := a.l2 ^^^ b.l2, l3 := a.l3 ^^^ b.l3 }

def v128And (a b : Vec128) : Vec128 :=
  { l0 := a.l0 &&& b.l0, l1 := a.l1 &&& b.l1, l2 := a.l2 &&& b.l2, l3 := a.l3 &&& b.l3 }

def v128Or (a b : Vec128) : Vec128 :=
  { l0 := a.l0 ||| b.l0, l1 := a.l1 ||| b.l1, l2 := a.l2 ||| b.l2, l3 := a.l3 ||| b.l3 }

/-- Exact 32-bit lane rotate-left by `n mod 32`. -/
def rol32Lane (x : BitVec 32) (n : Nat) : BitVec 32 :=
  let k := n % 32
  if k == 0 then x else (x <<< k) ||| (x >>> (32 - k))

/-- Packed 4×32-bit lane-wise rotate-left (`vprold`). -/
def v128Rol32x4 (v : Vec128) (n : Nat) : Vec128 :=
  { l0 := rol32Lane v.l0 n
    l1 := rol32Lane v.l1 n
    l2 := rol32Lane v.l2 n
    l3 := rol32Lane v.l3 n }

/-- Project low 64-bit lane from `(l1, l0)`. -/
def v128Lo64 (v : Vec128) : W :=
  v.l1 ++ v.l0

/-- Project high 64-bit lane from `(l3, l2)`. -/
def v128Hi64 (v : Vec128) : W :=
  v.l3 ++ v.l2

/-- Reconstruct `Vec128` from two 64-bit lanes `(lo, hi)`. -/
def v128Of64x2 (lo hi : W) : Vec128 :=
  { l0 := lo.extractLsb' 0 32
    l1 := lo.extractLsb' 32 32
    l2 := hi.extractLsb' 0 32
    l3 := hi.extractLsb' 32 32 }

/-- Packed 2×64-bit lane-wise rotate-left (`vprolq`). -/
def v128Rol64x2 (v : Vec128) (n : Nat) : Vec128 :=
  v128Of64x2 (rol64 (v128Lo64 v) n) (rol64 (v128Hi64 v) n)

/-! ### Bit-Level Algebraic & Lane-Wise Lemmas (Zero `bv_decide`, Zero `sorry`) -/

private theorem bv64_not_not (v : W) : ~~~(~~~v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bv64_shl_fuse (v : W) (c1 c2 : Nat) (h : c1 + c2 < 64) :
    (v <<< c1) <<< c2 = v <<< (c1 + c2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h2 : i < c2
  · have h12 : i < c1 + c2 := by omega
    simp [h2, h12]
  · by_cases h1 : i - c2 < c1
    · have h12 : i < c1 + c2 := by omega
      have hlt : i - c2 < 64 := by omega
      simp [h2, h1, h12, hlt]
    · have h12 : ¬ (i < c1 + c2) := by omega
      have hlt : i - c2 < 64 := by omega
      have hsub : i - c2 - c1 = i - (c1 + c2) := by omega
      simp [h2, h1, h12, hlt, hsub]

private theorem bv64_shr_fuse (v : W) (c1 c2 : Nat) (_h : c1 + c2 < 64) :
    (v >>> c1) >>> c2 = v >>> (c1 + c2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  have hadd : c1 + (c2 + i) = c1 + c2 + i := by omega
  rw [hadd]

private theorem rol64_getLsbD (v : W) (n i : Nat) (hi : i < 64) :
    (rol64 v n).getLsbD i = v.getLsbD ((i + (64 - n % 64)) % 64) := by
  unfold rol64
  by_cases hk : n % 64 = 0
  · simp only [hk, beq_self_eq_true, ↓reduceIte, Nat.sub_zero]
    have hmod : (i + 64) % 64 = i := by omega
    rw [hmod]
  · have hbeq : (n % 64 == 0) = false := beq_false_of_ne hk
    have hlt64 : n % 64 < 64 := Nat.mod_lt n (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases hic : i < n % 64
    · have hmod : (i + (64 - n % 64)) % 64 = 64 - n % 64 + i := by omega
      simp [hic, hmod]
    · have hge : 64 ≤ 64 - n % 64 + i := by omega
      have hfalse : v.getLsbD (64 - n % 64 + i) = false := BitVec.getLsbD_of_ge v _ hge
      have hmod : (i + (64 - n % 64)) % 64 = i - n % 64 := by omega
      simp [hic, hfalse, hmod]

theorem rol64_comp (v : W) (c1 c2 : Nat) :
    rol64 (rol64 v c1) c2 = rol64 v ((c1 + c2) % 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol64_getLsbD _ c2 i hi]
  have hmid : (i + (64 - c2 % 64)) % 64 < 64 := Nat.mod_lt _ (by omega)
  rw [rol64_getLsbD _ c1 _ hmid]
  rw [rol64_getLsbD _ ((c1 + c2) % 64) i hi]
  congr 1
  omega

private theorem rol32Lane_getLsbD (v : BitVec 32) (n i : Nat) (hi : i < 32) :
    (rol32Lane v n).getLsbD i = v.getLsbD ((i + (32 - n % 32)) % 32) := by
  unfold rol32Lane
  by_cases hk : n % 32 = 0
  · simp only [hk, beq_self_eq_true, ↓reduceIte, Nat.sub_zero]
    have hmod : (i + 32) % 32 = i := by omega
    rw [hmod]
  · have hbeq : (n % 32 == 0) = false := beq_false_of_ne hk
    have hlt32 : n % 32 < 32 := Nat.mod_lt n (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases hic : i < n % 32
    · have hmod : (i + (32 - n % 32)) % 32 = 32 - n % 32 + i := by omega
      simp [hic, hmod]
    · have hge : 32 ≤ 32 - n % 32 + i := by omega
      have hfalse : v.getLsbD (32 - n % 32 + i) = false := BitVec.getLsbD_of_ge v _ hge
      have hmod : (i + (32 - n % 32)) % 32 = i - n % 32 := by omega
      simp [hic, hfalse, hmod]

theorem rol32Lane_comp (v : BitVec 32) (c1 c2 : Nat) :
    rol32Lane (rol32Lane v c1) c2 = rol32Lane v ((c1 + c2) % 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rol32Lane_getLsbD _ c2 i hi]
  have hmid : (i + (32 - c2 % 32)) % 32 < 32 := Nat.mod_lt _ (by omega)
  rw [rol32Lane_getLsbD _ c1 _ hmid]
  rw [rol32Lane_getLsbD _ ((c1 + c2) % 32) i hi]
  congr 1
  omega

private theorem v128Lo64_of64x2 (lo hi : W) : v128Lo64 (v128Of64x2 lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [v128Lo64, v128Of64x2, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h32 : i < 32
  · simp [h32]
  · have hlt : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [h32, hlt, hadd]

private theorem v128Hi64_of64x2 (lo hi : W) : v128Hi64 (v128Of64x2 lo hi) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [v128Hi64, v128Of64x2, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h32 : i < 32
  · simp [h32]
  · have hlt : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [h32, hlt, hadd]

theorem v128Xor_self (v : Vec128) : v128Xor v v = v128Zero := by
  cases v; simp [v128Xor, v128Zero]

theorem v128And_self (v : Vec128) : v128And v v = v := by
  cases v; simp [v128And]

theorem v128Or_self (v : Vec128) : v128Or v v = v := by
  cases v; simp [v128Or]

theorem v128Rol32x4_comp (v : Vec128) (c1 c2 : Nat) :
    v128Rol32x4 (v128Rol32x4 v c1) c2 = v128Rol32x4 v ((c1 + c2) % 32) := by
  cases v
  simp [v128Rol32x4, rol32Lane_comp]

theorem v128Rol64x2_comp (v : Vec128) (c1 c2 : Nat) :
    v128Rol64x2 (v128Rol64x2 v c1) c2 = v128Rol64x2 v ((c1 + c2) % 64) := by
  simp only [v128Rol64x2, v128Lo64_of64x2, v128Hi64_of64x2, rol64_comp]

/-! ### Extended Instruction Set & Exact Byte Encodings -/

/-- Extended instruction set covering scalar algebraic/bitwise/shift/rotate rules
    and packed 4×32-bit / 2×64-bit SIMD lane rules. -/
inductive ExtRewriteInst where
  | nop
  | movRR      (dst src : Gpr)
  | movZero    (dst : Gpr)
  | movImm64   (dst : Gpr) (imm : W)
  | addImm     (r : Gpr) (imm : BitVec 32)
  | subImm     (r : Gpr) (imm : BitVec 32)
  | andImm     (r : Gpr) (imm : BitVec 32)
  | orImm      (r : Gpr) (imm : BitVec 32)
  | xorImm     (r : Gpr) (imm : BitVec 32)
  | shlImm8    (r : Gpr) (imm : UInt8)
  | shrImm8    (r : Gpr) (imm : UInt8)
  | rol64      (r : Gpr) (imm : UInt8)
  | addRR      (dst src : Gpr)
  | subRR      (dst src : Gpr)
  | andRR      (dst src : Gpr)
  | orRR       (dst src : Gpr)
  | xorRR      (dst src : Gpr)
  | notR       (r : Gpr)
  | bswap64    (r : Gpr)
  | vXorRR     (dst src : VReg)
  | vAndRR     (dst src : VReg)
  | vOrRR      (dst src : VReg)
  | vZero      (dst : VReg)
  | vRol32x4   (v : VReg) (imm : UInt8)
  | vRol64x2   (v : VReg) (imm : UInt8)
  | loadMem    (dst addrReg : Gpr)
  | storeMem   (addrReg valReg : Gpr)
  | cmpRR      (lhs rhs : Gpr)
  | condBranch (cc : CondCode) (target : Nat)
  | ret
  deriving DecidableEq, Repr

/-- Exact x86-64 / VEX byte encoding for `ExtRewriteInst`. -/
def encodeExtInst : ExtRewriteInst → List UInt8
  | .nop => [0x90]
  | .movRR dst src => [rwRexW src dst, 0x89, rwModRmRR src dst]
  | .movZero dst =>
    if dst.isExt then [0x45, 0x31, rwModRmRR dst dst]
    else [0x31, rwModRmRR dst dst]
  | .movImm64 dst imm =>
    [if dst.isExt then 0x49 else 0x48, (0xB8 : UInt8) + dst.low3] ++
      u32ToLeBytes (imm.extractLsb' 0 32) ++ u32ToLeBytes (imm.extractLsb' 32 32)
  | .addImm r imm =>
    [if r.isExt then 0x49 else 0x48, 0x81, (0xC0 : UInt8) + r.low3] ++ u32ToLeBytes imm
  | .subImm r imm =>
    [if r.isExt then 0x49 else 0x48, 0x81, (0xE8 : UInt8) + r.low3] ++ u32ToLeBytes imm
  | .andImm r imm =>
    [if r.isExt then 0x49 else 0x48, 0x81, (0xE0 : UInt8) + r.low3] ++ u32ToLeBytes imm
  | .orImm r imm =>
    [if r.isExt then 0x49 else 0x48, 0x81, (0xC8 : UInt8) + r.low3] ++ u32ToLeBytes imm
  | .xorImm r imm =>
    [if r.isExt then 0x49 else 0x48, 0x81, (0xF0 : UInt8) + r.low3] ++ u32ToLeBytes imm
  | .shlImm8 r imm =>
    [if r.isExt then 0x49 else 0x48, 0xC1, (0xE0 : UInt8) + r.low3, imm]
  | .shrImm8 r imm =>
    [if r.isExt then 0x49 else 0x48, 0xC1, (0xE8 : UInt8) + r.low3, imm]
  | .rol64 r imm =>
    [if r.isExt then 0x49 else 0x48, 0xC1, (0xC0 : UInt8) + r.low3, imm]
  | .addRR dst src => [rwRexW src dst, 0x01, rwModRmRR src dst]
  | .subRR dst src => [rwRexW src dst, 0x29, rwModRmRR src dst]
  | .andRR dst src => [rwRexW src dst, 0x21, rwModRmRR src dst]
  | .orRR dst src  => [rwRexW src dst, 0x09, rwModRmRR src dst]
  | .xorRR dst src => [rwRexW src dst, 0x31, rwModRmRR src dst]
  | .notR r        => [if r.isExt then 0x49 else 0x48, 0xF7, (0xD0 : UInt8) + r.low3]
  | .bswap64 r     => [if r.isExt then 0x49 else 0x48, 0x0F, (0xC8 : UInt8) + r.low3]
  | .vXorRR dst src =>
    [0xC5, (0xF9 : UInt8) - (dst.enc <<< 3), 0xEF, (0xC0 : UInt8) ||| (dst.enc <<< 3) ||| src.enc]
  | .vAndRR dst src =>
    [0xC5, (0xF9 : UInt8) - (dst.enc <<< 3), 0xDB, (0xC0 : UInt8) ||| (dst.enc <<< 3) ||| src.enc]
  | .vOrRR dst src =>
    [0xC5, (0xF9 : UInt8) - (dst.enc <<< 3), 0xEB, (0xC0 : UInt8) ||| (dst.enc <<< 3) ||| src.enc]
  | .vZero dst =>
    -- 3-byte SSE `xorps xmm{dst}, xmm{dst}` (`0x0F 0x57 /r`): zeroes all 128 bits of xmm without touching MMX/x87!
    [0x0F, 0x57, (0xC0 : UInt8) ||| (dst.enc <<< 3) ||| dst.enc]
  | .vRol32x4 v imm =>
    -- EVEX.128.66.0F.W0 72 /1 ib (VPROLD xmm{v}, xmm{v}, imm8), 7 bytes
    [0x62, 0xF1, (0x7D : UInt8) - (v.enc <<< 3), 0x08, 0x72, (0xC8 : UInt8) ||| v.enc, imm]
  | .vRol64x2 v imm =>
    -- EVEX.128.66.0F.W1 72 /1 ib (VPROLQ xmm{v}, xmm{v}, imm8), 7 bytes
    [0x62, 0xF1, (0xFD : UInt8) - (v.enc <<< 3), 0x08, 0x72, (0xC8 : UInt8) ||| v.enc, imm]
  | .loadMem dst addrReg =>
    if addrReg.low3 == 4 then
      [rwRexW dst addrReg, 0x8B, (dst.low3 <<< 3) ||| 4, 0x24]
    else if addrReg.low3 == 5 then
      [rwRexW dst addrReg, 0x8B, (0x40 : UInt8) ||| (dst.low3 <<< 3) ||| 5, 0x00]
    else
      [rwRexW dst addrReg, 0x8B, (dst.low3 <<< 3) ||| addrReg.low3]
  | .storeMem addrReg valReg =>
    if addrReg.low3 == 4 then
      [rwRexW valReg addrReg, 0x89, (valReg.low3 <<< 3) ||| 4, 0x24]
    else if addrReg.low3 == 5 then
      [rwRexW valReg addrReg, 0x89, (0x40 : UInt8) ||| (valReg.low3 <<< 3) ||| 5, 0x00]
    else
      [rwRexW valReg addrReg, 0x89, (valReg.low3 <<< 3) ||| addrReg.low3]
  | .cmpRR lhs rhs => [rwRexW rhs lhs, 0x39, rwModRmRR rhs lhs]
  | .condBranch cc _ => [0x0F, rwCondOpcode cc, 0x00, 0x00, 0x00, 0x00]
  | .ret => [0xC3]

def extBytesLen (prog : List ExtRewriteInst) : Nat :=
  (prog.flatMap encodeExtInst).length

def extByteOffset (prog : List ExtRewriteInst) (pc : Nat) : Nat :=
  extBytesLen (prog.take pc)

/-- Signed 32-bit RIP-relative byte displacement `byteOffset(prog, target) - byteOffset(prog, pc + 1)`
    for `Jcc rel32` (`[R2-P0-3]`). -/
def extRel32 (prog : List ExtRewriteInst) (pc target : Nat) : BitVec 32 :=
  BitVec.ofInt 32 ((extByteOffset prog target : Int) - (extByteOffset prog (pc + 1) : Int))

/-- Context-aware x86-64 instruction encoder emitting TRUE RIP-relative `rel32` byte
    displacements for `.condBranch` (`[R2-P0-3]`). -/
def encodeExtInstAt (prog : List ExtRewriteInst) (pc : Nat) : ExtRewriteInst → List UInt8
  | .condBranch cc target => [0x0F, rwCondOpcode cc] ++ u32ToLeBytes (extRel32 prog pc target)
  | ins => encodeExtInst ins

def encodeExtProgAux (prog : List ExtRewriteInst) : Nat → List ExtRewriteInst → List UInt8
  | _, [] => []
  | pc, ins :: rest => encodeExtInstAt prog pc ins ++ encodeExtProgAux prog (pc + 1) rest

/-- Full program x86-64 byte encoder with TRUE RIP-relative `rel32` branch displacements (`[R2-P0-3]`). -/
def encodeExtProg (prog : List ExtRewriteInst) : List UInt8 :=
  encodeExtProgAux prog 0 prog

private theorem encodeExtInstAt_length (prog : List ExtRewriteInst) (pc : Nat) (ins : ExtRewriteInst) :
    (encodeExtInstAt prog pc ins).length = (encodeExtInst ins).length := by
  cases ins <;> simp [encodeExtInstAt, encodeExtInst, u32ToLeBytes]

private theorem encodeExtProgAux_length (prog : List ExtRewriteInst) :
    ∀ (pc : Nat) (suffix : List ExtRewriteInst),
      (encodeExtProgAux prog pc suffix).length = (suffix.flatMap encodeExtInst).length
  | _, [] => rfl
  | pc, ins :: rest => by
      simp only [encodeExtProgAux, List.length_append, List.flatMap_cons,
        encodeExtInstAt_length, encodeExtProgAux_length prog (pc + 1) rest]

theorem encodeExtProg_length_eq_extBytesLen (prog : List ExtRewriteInst) :
    (encodeExtProg prog).length = extBytesLen prog :=
  encodeExtProgAux_length prog 0 prog

private theorem extBytesLen_nil : extBytesLen [] = 0 := rfl

private theorem extBytesLen_cons (ins : ExtRewriteInst) (rest : List ExtRewriteInst) :
    extBytesLen (ins :: rest) = (encodeExtInst ins).length + extBytesLen rest := by
  simp [extBytesLen]

private theorem extBytesLen_append (p q : List ExtRewriteInst) :
    extBytesLen (p ++ q) = extBytesLen p + extBytesLen q := by
  induction p with
  | nil => simp [extBytesLen_nil]
  | cons x xs ih => simp [List.cons_append, extBytesLen_cons, ih, Nat.add_assoc]

/-- Explicit machine state carrying arbitrary non-default `(regs0, vregs0, mem0)`. -/
structure ExtRWState where
  pc     : Nat
  regs   : RegFile
  vregs  : VRegFile
  flags  : Option X86Flags
  mem    : Mem
  halted : Bool
  fault  : Bool

def mkInitExtState (regs0 : RegFile) (vregs0 : VRegFile) (mem0 : Mem) : ExtRWState :=
  { pc := 0, regs := regs0, vregs := vregs0, flags := none, mem := mem0,
    halted := false, fault := false }

/-- Pure single-instruction execution with restricted-flag discipline and instruction-derived
    observable `LeakEvent` trace. -/
def stepExtInst (bpc : Nat) (ins : ExtRewriteInst) (s : ExtRWState) :
    ExtRWState × List LeakEvent :=
  let fetchEv := LeakEvent.fetchPC bpc
  match ins with
  | .nop => ({ s with pc := s.pc + 1 }, [fetchEv])
  | .movRR dst src =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (s.regs src) }, [fetchEv])
  | .movZero dst =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst 0#64, flags := none }, [fetchEv])
  | .movImm64 dst imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst imm }, [fetchEv])
  | .addImm r imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (s.regs r + BitVec.signExtend 64 imm), flags := none }, [fetchEv])
  | .subImm r imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (s.regs r - BitVec.signExtend 64 imm), flags := none }, [fetchEv])
  | .andImm r imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (s.regs r &&& BitVec.signExtend 64 imm), flags := none }, [fetchEv])
  | .orImm r imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (s.regs r ||| BitVec.signExtend 64 imm), flags := none }, [fetchEv])
  | .xorImm r imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (s.regs r ^^^ BitVec.signExtend 64 imm), flags := none }, [fetchEv])
  | .shlImm8 r imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (s.regs r <<< (imm.toNat % 64)), flags := none }, [fetchEv])
  | .shrImm8 r imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (s.regs r >>> (imm.toNat % 64)), flags := none }, [fetchEv])
  | .rol64 r imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (rol64 (s.regs r) imm.toNat), flags := none }, [fetchEv])
  | .addRR dst src =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (s.regs dst + s.regs src), flags := none }, [fetchEv])
  | .subRR dst src =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (s.regs dst - s.regs src), flags := none }, [fetchEv])
  | .andRR dst src =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (s.regs dst &&& s.regs src), flags := none }, [fetchEv])
  | .orRR dst src =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (s.regs dst ||| s.regs src), flags := none }, [fetchEv])
  | .xorRR dst src =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (s.regs dst ^^^ s.regs src), flags := none }, [fetchEv])
  | .notR r =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (~~~(s.regs r)) }, [fetchEv])
  | .bswap64 r =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs r (bswap64 (s.regs r)), flags := none }, [fetchEv])
  | .vXorRR dst src =>
    ({ s with pc := s.pc + 1, vregs := updateVReg s.vregs dst (v128Xor (s.vregs dst) (s.vregs src)) }, [fetchEv])
  | .vAndRR dst src =>
    ({ s with pc := s.pc + 1, vregs := updateVReg s.vregs dst (v128And (s.vregs dst) (s.vregs src)) }, [fetchEv])
  | .vOrRR dst src =>
    ({ s with pc := s.pc + 1, vregs := updateVReg s.vregs dst (v128Or (s.vregs dst) (s.vregs src)) }, [fetchEv])
  | .vZero dst =>
    ({ s with pc := s.pc + 1, vregs := updateVReg s.vregs dst v128Zero }, [fetchEv])
  | .vRol32x4 v imm =>
    ({ s with pc := s.pc + 1, vregs := updateVReg s.vregs v (v128Rol32x4 (s.vregs v) imm.toNat) }, [fetchEv])
  | .vRol64x2 v imm =>
    ({ s with pc := s.pc + 1, vregs := updateVReg s.vregs v (v128Rol64x2 (s.vregs v) imm.toNat) }, [fetchEv])
  | .loadMem dst addrReg =>
    let addr := s.regs addrReg
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (readMem64Le s.mem addr) },
     [fetchEv, .memAccess bpc addr])
  | .storeMem addrReg valReg =>
    let addr := s.regs addrReg
    ({ s with pc := s.pc + 1, mem := writeMem64Le s.mem addr (s.regs valReg) },
     [fetchEv, .memAccess bpc addr])
  | .cmpRR lhs rhs =>
    ({ s with pc := s.pc + 1, flags := some (flagsOfSub (s.regs lhs) (s.regs rhs)) }, [fetchEv])
  | .condBranch cc target =>
    match s.flags with
    | none => ({ s with fault := true }, [fetchEv])
    | some fl =>
      let taken := evalCond cc fl
      ({ s with pc := if taken then target else s.pc + 1 }, [fetchEv, .branchTaken bpc taken])
  | .ret => ({ s with halted := true }, [fetchEv])

def stepExt (prog : List ExtRewriteInst) (s : ExtRWState) : ExtRWState × List LeakEvent :=
  if s.halted || s.fault then (s, [])
  else
    match prog[s.pc]? with
    | none => ({ s with fault := true }, [])
    | some ins => stepExtInst (extByteOffset prog s.pc) ins s

def execExt (prog : List ExtRewriteInst) : Nat → ExtRWState → Option (ExtRWState × List LeakEvent)
  | 0, s => if s.halted && !s.fault then some (s, []) else none
  | fuel + 1, s =>
    if s.fault then none
    else if s.halted then some (s, [])
    else
      let (s', evs) := stepExt prog s
      match execExt prog fuel s' with
      | none => none
      | some (sf, rest) => some (sf, evs ++ rest)

/-- Functional equivalence on halted final states: `rax`, all System V preserved GPRs,
    all packed 128-bit vector registers `v0..v3`, and exact final `mem`. -/
def ExtFunctionalEquiv (sf₁ sf₂ : ExtRWState) : Prop :=
  sf₁.halted = true ∧ sf₂.halted = true ∧
  sf₁.fault = false ∧ sf₂.fault = false ∧
  sf₂.regs .rax = sf₁.regs .rax ∧
  sf₂.vregs = sf₁.vregs ∧
  sf₂.mem = sf₁.mem ∧
  (∀ r : Gpr, r.isSysVPreserved = true → sf₂.regs r = sf₁.regs r)

theorem ExtFunctionalEquiv.refl {s : ExtRWState} (hh : s.halted = true) (hf : s.fault = false) :
    ExtFunctionalEquiv s s :=
  ⟨hh, hh, hf, hf, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem ExtFunctionalEquiv.trans {s₁ s₂ s₃ : ExtRWState}
    (h12 : ExtFunctionalEquiv s₁ s₂) (h23 : ExtFunctionalEquiv s₂ s₃) :
    ExtFunctionalEquiv s₁ s₃ := by
  rcases h12 with ⟨hh1, _, hf1, _, hrax12, hv12, hmem12, hsys12⟩
  rcases h23 with ⟨_, hh3, _, hf3, hrax23, hv23, hmem23, hsys23⟩
  exact ⟨hh1, hh3, hf1, hf3, hrax23.trans hrax12, hv23.trans hv12, hmem23.trans hmem12,
    fun r hr => (hsys23 r hr).trans (hsys12 r hr)⟩

theorem execExt_fuel_mono (prog : List ExtRewriteInst) :
    ∀ {f₁ f₂ : Nat} {s sf : ExtRWState} {tr : List LeakEvent},
      f₁ ≤ f₂ → execExt prog f₁ s = some (sf, tr) → execExt prog f₂ s = some (sf, tr) := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ s sf tr _ hex
    cases f₂ with
    | zero => exact hex
    | succ f₂' =>
      simp only [execExt] at hex ⊢
      by_cases hf : s.fault = true
      · simp [hf] at hex
      · by_cases hh : s.halted = true
        · simp [hf, hh] at hex ⊢; exact hex
        · simp [hf, hh] at hex
  | succ f₁' ih =>
    intro f₂ s sf tr hle hex
    cases f₂ with
    | zero => omega
    | succ f₂' =>
      simp only [execExt] at hex ⊢
      by_cases hf : s.fault = true
      · simp [hf] at hex
      · by_cases hh : s.halted = true
        · simp [hf, hh] at hex ⊢; exact hex
        · simp only [hf, hh, Bool.false_eq_true, ↓reduceIte] at hex ⊢
          cases hrec : execExt prog f₁' (stepExt prog s).1 with
          | none => rw [hrec] at hex; cases hex
          | some p =>
            rw [hrec] at hex
            have hrec2 := ih (by omega : f₁' ≤ f₂') hrec
            rw [hrec2]; exact hex

/-! ============================================================================
    SECTION 2: 24 Certified Extended Rewrite Rules (IDs 101–124)
    ============================================================================ -/

def isExtStraightLineInst : ExtRewriteInst → Bool
  | .condBranch _ _ => false
  | .ret            => false
  | _               => true

def isExtStraightLineWindow (w : List ExtRewriteInst) : Bool :=
  w.all isExtStraightLineInst

def execExtWindow : List ExtRewriteInst → ExtRWState → ExtRWState
  | [], s => s
  | ins :: rest, s => execExtWindow rest (stepExtInst 0 ins s).1

/-- Certified extended rewrite rule carrying monotonic instruction & byte non-growth proofs
    and universal semantic soundness over arbitrary `(regs, vregs, flags, mem)`. -/
structure ExtRewriteRule where
  ruleId          : Nat
  pattern         : List ExtRewriteInst
  replacement     : List ExtRewriteInst
  flagsDeadAfter  : Bool
  patNonEmpty     : 0 < pattern.length
  patStraightLine : isExtStraightLineWindow pattern = true
  repStraightLine : isExtStraightLineWindow replacement = true
  lenLe           : replacement.length ≤ pattern.length
  bytesLe         : extBytesLen replacement ≤ extBytesLen pattern
  sound           : ∀ (s₁ s₂ : ExtRWState),
    s₁.halted = false → s₁.fault = false →
    s₂.halted = false → s₂.fault = false →
    s₁.regs = s₂.regs →
    s₁.vregs = s₂.vregs →
    s₁.mem = s₂.mem →
    (flagsDeadAfter = false → s₁.flags = s₂.flags) →
    let s₁' := execExtWindow pattern s₁
    let s₂' := execExtWindow replacement s₂
    s₁'.halted = false ∧ s₁'.fault = false ∧
    s₂'.halted = false ∧ s₂'.fault = false ∧
    s₁'.regs = s₂'.regs ∧
    s₁'.vregs = s₂'.vregs ∧
    s₁'.mem = s₂'.mem ∧
    (flagsDeadAfter = false → s₁'.flags = s₂'.flags)

private theorem updateReg_overwrite (regs : RegFile) (r : Gpr) (v₁ v₂ : W) :
    updateReg (updateReg regs r v₁) r v₂ = updateReg regs r v₂ := by
  funext g
  by_cases h : g = r
  · subst h; simp [updateReg_eq]
  · rw [updateReg_ne _ _ h, updateReg_ne _ _ h, updateReg_ne _ _ h]

private theorem updateReg_self (regs : RegFile) (r : Gpr) :
    updateReg regs r (regs r) = regs := by
  funext g
  by_cases h : g = r
  · subst h; simp [updateReg_eq]
  · rw [updateReg_ne _ _ h]

private theorem encodeExtInst_movZero_le_3 (r : Gpr) :
    (encodeExtInst (.movZero r)).length ≤ 3 := by
  cases h : r.isExt <;> simp [encodeExtInst, h]

/-- Rule 101: `[nop]` (1 B) -> `[]` (0 B). -/
def rule101_nop_elim : ExtRewriteRule where
  ruleId := 101
  pattern := [.nop]
  replacement := []
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm hfl
    exact ⟨hh1, hf1, hh2, hf2, hr, hv, hm, fun h => hfl h⟩

private theorem signExtend64_zero32 : BitVec.signExtend 64 (0#32) = 0#64 := rfl

private theorem signExtend64_xor32 (c1 c2 : BitVec 32) :
    BitVec.signExtend 64 c1 ^^^ BitVec.signExtend 64 c2 = BitVec.signExtend 64 (c1 ^^^ c2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, BitVec.msb_eq_getLsbD_last]

/-- Signed 32-bit addition non-overflow guard: `sext64(c1) + sext64(c2) = sext64(c1 + c2)`. -/
def addImm32NoOverflow (c1 c2 : BitVec 32) : Bool :=
  (BitVec.signExtend 64 c1 + BitVec.signExtend 64 c2) == BitVec.signExtend 64 (c1 + c2)

/-- Rule 102: `[addImm r 0]` (7 B) -> `[]` (0 B). -/
def rule102_add_zero_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 102
  pattern := [.addImm r 0#32]
  replacement := []
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, signExtend64_zero32, updateReg_self, hr]

/-- Rule 103: `[subImm r 0]` (7 B) -> `[]` (0 B). -/
def rule103_sub_zero_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 103
  pattern := [.subImm r 0#32]
  replacement := []
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, signExtend64_zero32, updateReg_self, hr]

/-- Rule 104: `[orImm r 0]` (7 B) -> `[]` (0 B). -/
def rule104_or_zero_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 104
  pattern := [.orImm r 0#32]
  replacement := []
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, signExtend64_zero32, updateReg_self, hr]

/-- Rule 105: `[xorImm r 0]` (7 B) -> `[]` (0 B). -/
def rule105_xor_zero_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 105
  pattern := [.xorImm r 0#32]
  replacement := []
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, signExtend64_zero32, updateReg_self, hr]

/-- Rule 106: `[shlImm8 r 0]` (4 B) -> `[]` (0 B). -/
def rule106_shl_zero_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 106
  pattern := [.shlImm8 r 0]
  replacement := []
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, updateReg_self, hr]

/-- Rule 107: `[shrImm8 r 0]` (4 B) -> `[]` (0 B). -/
def rule107_shr_zero_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 107
  pattern := [.shrImm8 r 0]
  replacement := []
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, updateReg_self, hr]

/-- Rule 108: `[xorRR r r]` (3 B) -> `[movZero r]` (2–3 B canonical zero idiom). -/
def rule108_xor_self_zero (r : Gpr) : ExtRewriteRule where
  ruleId := 108
  pattern := [.xorRR r r]
  replacement := [.movZero r]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.le_refl 1
  bytesLe := by
    have h := encodeExtInst_movZero_le_3 r
    simp only [extBytesLen, encodeExtProg, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hpat : (encodeExtInst (.xorRR r r)).length = 3 := rfl
    omega
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun _ => rfl⟩
    simp [execExtWindow, stepExtInst, hr]

/-- Rule 109: `[subRR r r]` (3 B) -> `[movZero r]` (2–3 B canonical zero idiom). -/
def rule109_sub_self_zero (r : Gpr) : ExtRewriteRule where
  ruleId := 109
  pattern := [.subRR r r]
  replacement := [.movZero r]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.le_refl 1
  bytesLe := by
    have h := encodeExtInst_movZero_le_3 r
    simp only [extBytesLen, encodeExtProg, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hpat : (encodeExtInst (.subRR r r)).length = 3 := rfl
    omega
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun _ => rfl⟩
    simp [execExtWindow, stepExtInst, hr]

/-- Rule 110: `[andRR r r]` (3 B) -> `[]` (0 B). -/
def rule110_and_self_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 110
  pattern := [.andRR r r]
  replacement := []
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, updateReg_self, hr]

/-- Rule 111: `[orRR r r]` (3 B) -> `[]` (0 B). -/
def rule111_or_self_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 111
  pattern := [.orRR r r]
  replacement := []
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, updateReg_self, hr]

/-- Rule 112: `[andImm r 0]` (7 B) -> `[movZero r]` (2–3 B). -/
def rule112_and_zero_elim (r : Gpr) : ExtRewriteRule where
  ruleId := 112
  pattern := [.andImm r 0#32]
  replacement := [.movZero r]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.le_refl 1
  bytesLe := by
    have h := encodeExtInst_movZero_le_3 r
    simp only [extBytesLen, encodeExtProg, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hpat : (encodeExtInst (.andImm r 0#32)).length = 7 := by
      simp [encodeExtInst, u32ToLeBytes]
    omega
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun _ => rfl⟩
    simp [execExtWindow, stepExtInst, signExtend64_zero32, hr]

/-- Rule 113: `[movImm64 r 0]` (10 B) -> `[movZero r]` (2–3 B, `-7 to -8 B`). -/
def rule113_mov_imm_zero_canon (r : Gpr) : ExtRewriteRule where
  ruleId := 113
  pattern := [.movImm64 r 0#64]
  replacement := [.movZero r]
  flagsDeadAfter := true
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.le_refl 1
  bytesLe := by
    have h := encodeExtInst_movZero_le_3 r
    simp only [extBytesLen, encodeExtProg, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hpat : (encodeExtInst (.movImm64 r 0#64)).length = 10 := by
      simp [encodeExtInst, u32ToLeBytes]
    omega
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => Bool.noConfusion h⟩
    simp [execExtWindow, stepExtInst, hr]

/-- Rule 114: `[shlImm8 r c1, shlImm8 r c2]` (`c1 + c2 < 64`, 8 B) -> `[shlImm8 r (c1 + c2)]` (4 B). -/
def rule114_shl_fuse (r : Gpr) (c1 c2 : UInt8) (hsum : c1.toNat + c2.toNat < 64) : ExtRewriteRule where
  ruleId := 114
  pattern := [.shlImm8 r c1, .shlImm8 r c2]
  replacement := [.shlImm8 r (c1 + c2)]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := by simp
  bytesLe := by simp [extBytesLen, encodeExtProg, encodeExtInst]
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun _ => rfl⟩
    have hc1 : c1.toNat % 64 = c1.toNat := Nat.mod_eq_of_lt (by omega)
    have hc2 : c2.toNat % 64 = c2.toNat := Nat.mod_eq_of_lt (by omega)
    have hadd : (c1 + c2).toNat % 64 = c1.toNat + c2.toNat := by
      have : (c1 + c2).toNat = (c1.toNat + c2.toNat) % 256 := rfl
      omega
    simp only [execExtWindow, stepExtInst, updateReg_eq, updateReg_overwrite, hr, hc1, hc2, hadd]
    rw [bv64_shl_fuse (s₂.regs r) c1.toNat c2.toNat hsum]

/-- Rule 115: `[shrImm8 r c1, shrImm8 r c2]` (`c1 + c2 < 64`, 8 B) -> `[shrImm8 r (c1 + c2)]` (4 B). -/
def rule115_shr_fuse (r : Gpr) (c1 c2 : UInt8) (hsum : c1.toNat + c2.toNat < 64) : ExtRewriteRule where
  ruleId := 115
  pattern := [.shrImm8 r c1, .shrImm8 r c2]
  replacement := [.shrImm8 r (c1 + c2)]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := by simp
  bytesLe := by simp [extBytesLen, encodeExtProg, encodeExtInst]
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun _ => rfl⟩
    have hc1 : c1.toNat % 64 = c1.toNat := Nat.mod_eq_of_lt (by omega)
    have hc2 : c2.toNat % 64 = c2.toNat := Nat.mod_eq_of_lt (by omega)
    have hadd : (c1 + c2).toNat % 64 = c1.toNat + c2.toNat := by
      have : (c1 + c2).toNat = (c1.toNat + c2.toNat) % 256 := rfl
      omega
    simp only [execExtWindow, stepExtInst, updateReg_eq, updateReg_overwrite, hr, hc1, hc2, hadd]
    rw [bv64_shr_fuse (s₂.regs r) c1.toNat c2.toNat hsum]

/-- Rule 116: `[rol64 r c1, rol64 r c2]` (8 B) -> `[rol64 r ((c1 + c2) % 64)]` (4 B). -/
def rule116_rol64_fuse (r : Gpr) (c1 c2 : UInt8) : ExtRewriteRule where
  ruleId := 116
  pattern := [.rol64 r c1, .rol64 r c2]
  replacement := [.rol64 r (UInt8.ofNat ((c1.toNat + c2.toNat) % 64))]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := by simp
  bytesLe := by simp [extBytesLen, encodeExtProg, encodeExtInst]
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun _ => rfl⟩
    have hto : (UInt8.ofNat ((c1.toNat + c2.toNat) % 64)).toNat = (c1.toNat + c2.toNat) % 64 := by
      have hlt : (c1.toNat + c2.toNat) % 64 < 256 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      simp [Nat.mod_eq_of_lt hlt]
    simp only [execExtWindow, stepExtInst, updateReg_eq, updateReg_overwrite, hr, hto]
    rw [rol64_comp]

/-- Rule 117: `[notR r, notR r]` (6 B) -> `[]` (0 B). -/
def rule117_double_not_cancel (r : Gpr) : ExtRewriteRule where
  ruleId := 117
  pattern := [.notR r, .notR r]
  replacement := []
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 2
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm hfl
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun h => hfl h⟩
    simp only [execExtWindow, stepExtInst, updateReg_eq, updateReg_overwrite, bv64_not_not,
      updateReg_self, hr]

/-- Rule 118: `[addImm r c1, addImm r c2]` (14 B) -> `[addImm r (c1 + c2)]` (7 B),
    guarded against signed 32-bit overflow (`sext64(c1) + sext64(c2) = sext64(c1 + c2)`). -/
def rule118_add_imm_fuse (r : Gpr) (c1 c2 : BitVec 32)
    (hno : addImm32NoOverflow c1 c2 = true) : ExtRewriteRule where
  ruleId := 118
  pattern := [.addImm r c1, .addImm r c2]
  replacement := [.addImm r (c1 + c2)]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := by simp
  bytesLe := by simp [extBytesLen, encodeExtProg, encodeExtInst, u32ToLeBytes]
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun _ => rfl⟩
    have hsext : BitVec.signExtend 64 c1 + BitVec.signExtend 64 c2 = BitVec.signExtend 64 (c1 + c2) := by
      simpa [addImm32NoOverflow, beq_iff_eq] using hno
    simp only [execExtWindow, stepExtInst, updateReg_eq, updateReg_overwrite, hr, BitVec.add_assoc, hsext]

/-- Rule 119: `[xorImm r c1, xorImm r c2]` (14 B) -> `[xorImm r (c1 ^^^ c2)]` (7 B). -/
def rule119_xor_imm_fuse (r : Gpr) (c1 c2 : BitVec 32) : ExtRewriteRule where
  ruleId := 119
  pattern := [.xorImm r c1, .xorImm r c2]
  replacement := [.xorImm r (c1 ^^^ c2)]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := by simp
  bytesLe := by simp [extBytesLen, encodeExtProg, encodeExtInst, u32ToLeBytes]
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm _
    refine ⟨hh1, hf1, hh2, hf2, ?_, hv, hm, fun _ => rfl⟩
    simp only [execExtWindow, stepExtInst, updateReg_eq, updateReg_overwrite, hr, BitVec.xor_assoc,
      signExtend64_xor32]

/-- Rule 120 (Packed SIMD): `[vXorRR v v]` (4 B) -> `[vZero v]` (3 B SSE `xorps`). -/
def rule120_v_xor_self_zero (v : VReg) : ExtRewriteRule where
  ruleId := 120
  pattern := [.vXorRR v v]
  replacement := [.vZero v]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.le_refl 1
  bytesLe := by simp [extBytesLen, encodeExtProg, encodeExtInst]
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm hfl
    refine ⟨hh1, hf1, hh2, hf2, hr, ?_, hm, fun h => hfl h⟩
    simp [execExtWindow, stepExtInst, v128Xor_self, hv]

/-- Rule 121 (Packed 4×32-bit SIMD): `[vRol32x4 v c1, vRol32x4 v c2]` (14 B) ->
    `[vRol32x4 v ((c1 + c2) % 32)]` (7 B, `-7 B`). -/
def rule121_v_rol32x4_fuse (v : VReg) (c1 c2 : UInt8) : ExtRewriteRule where
  ruleId := 121
  pattern := [.vRol32x4 v c1, .vRol32x4 v c2]
  replacement := [.vRol32x4 v (UInt8.ofNat ((c1.toNat + c2.toNat) % 32))]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := by simp
  bytesLe := by simp [extBytesLen, encodeExtProg, encodeExtInst]
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm hfl
    refine ⟨hh1, hf1, hh2, hf2, hr, ?_, hm, fun h => hfl h⟩
    have hto : (UInt8.ofNat ((c1.toNat + c2.toNat) % 32)).toNat = (c1.toNat + c2.toNat) % 32 := by
      have hlt : (c1.toNat + c2.toNat) % 32 < 256 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      simp [Nat.mod_eq_of_lt hlt]
    simp only [execExtWindow, stepExtInst, updateVReg_eq, updateVReg_overwrite, hv, hto]
    rw [v128Rol32x4_comp]

/-- Rule 122 (Packed 2×64-bit SIMD): `[vRol64x2 v c1, vRol64x2 v c2]` (10 B) ->
    `[vRol64x2 v ((c1 + c2) % 64)]` (5 B). -/
def rule122_v_rol64x2_fuse (v : VReg) (c1 c2 : UInt8) : ExtRewriteRule where
  ruleId := 122
  pattern := [.vRol64x2 v c1, .vRol64x2 v c2]
  replacement := [.vRol64x2 v (UInt8.ofNat ((c1.toNat + c2.toNat) % 64))]
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := by simp
  bytesLe := by simp [extBytesLen, encodeExtProg, encodeExtInst]
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm hfl
    refine ⟨hh1, hf1, hh2, hf2, hr, ?_, hm, fun h => hfl h⟩
    have hto : (UInt8.ofNat ((c1.toNat + c2.toNat) % 64)).toNat = (c1.toNat + c2.toNat) % 64 := by
      have hlt : (c1.toNat + c2.toNat) % 64 < 256 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      simp [Nat.mod_eq_of_lt hlt]
    simp only [execExtWindow, stepExtInst, updateVReg_eq, updateVReg_overwrite, hv, hto]
    rw [v128Rol64x2_comp]

/-- Rule 123 (Packed SIMD): `[vAndRR v v]` (4 B) -> `[]` (0 B). -/
def rule123_v_and_self_elim (v : VReg) : ExtRewriteRule where
  ruleId := 123
  pattern := [.vAndRR v v]
  replacement := []
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm hfl
    refine ⟨hh1, hf1, hh2, hf2, hr, ?_, hm, fun h => hfl h⟩
    simp [execExtWindow, stepExtInst, v128And_self, updateVReg_self, hv]

/-- Rule 124 (Packed SIMD): `[vOrRR v v]` (4 B) -> `[]` (0 B). -/
def rule124_v_or_self_elim (v : VReg) : ExtRewriteRule where
  ruleId := 124
  pattern := [.vOrRR v v]
  replacement := []
  flagsDeadAfter := false
  patNonEmpty := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe := Nat.zero_le 1
  bytesLe := Nat.zero_le _
  sound := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm hfl
    refine ⟨hh1, hf1, hh2, hf2, hr, ?_, hm, fun h => hfl h⟩
    simp [execExtWindow, stepExtInst, v128Or_self, updateVReg_self, hv]

/-- Combined certified rule inventory across `NobleRewriteTraceSem` (5) + `NobleRewriteTraceExt`
    base scalar/SIMD (24) + Wave 52 corpus x86-64 & AArch64 rules (21) = 50 proved rules. -/
def totalCertifiedRewriteRuleCount : Nat := 5 + 24 + 21

theorem totalCertifiedRewriteRuleCount_ge_20 : 20 ≤ totalCertifiedRewriteRuleCount := by decide

theorem totalCertifiedRewriteRuleCount_eq_50 : totalCertifiedRewriteRuleCount = 50 := rfl

/-! ============================================================================
    SECTION 3: Compositional Trace Replay & One-Time Soundness (`replayExtRewriteTrace_sound`)
    ============================================================================ -/

def remapExtInst (off oldLen newLen : Nat) : ExtRewriteInst → ExtRewriteInst
  | .condBranch cc tgt => .condBranch cc (remapIndex off oldLen newLen tgt)
  | ins                => ins

private theorem encodeExtInst_remap_len (off oldLen newLen : Nat) (ins : ExtRewriteInst) :
    (encodeExtInst (remapExtInst off oldLen newLen ins)).length = (encodeExtInst ins).length := by
  cases ins <;> simp [remapExtInst, encodeExtInst, u32ToLeBytes]

private theorem extBytesLen_map_remap (off oldLen newLen : Nat) (p : List ExtRewriteInst) :
    extBytesLen (p.map (remapExtInst off oldLen newLen)) = extBytesLen p := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [extBytesLen_cons, encodeExtInst_remap_len, ih]

def spliceExtAndRemap (prog : List ExtRewriteInst) (off oldLen : Nat)
    (replacement : List ExtRewriteInst) : List ExtRewriteInst :=
  let pre  := (prog.take off).map (remapExtInst off oldLen replacement.length)
  let post := (prog.drop (off + oldLen)).map (remapExtInst off oldLen replacement.length)
  pre ++ replacement ++ post

def checkExtNoInteriorJump (prog : List ExtRewriteInst) (off oldLen : Nat) : Bool :=
  prog.all fun ins =>
    match ins with
    | .condBranch _ tgt => decide (tgt ≤ off ∨ off + oldLen ≤ tgt)
    | _                 => true

def checkExtFlagsDeadFrom (prog : List ExtRewriteInst) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pc =>
    match prog[pc]? with
    | none => false
    | some .ret => true
    | some (.cmpRR _ _) => true
    | some (.movZero _) | some (.addImm _ _) | some (.subImm _ _) | some (.andImm _ _)
    | some (.orImm _ _) | some (.xorImm _ _) | some (.shlImm8 _ _) | some (.shrImm8 _ _)
    | some (.rol64 _ _) | some (.addRR _ _) | some (.subRR _ _) | some (.andRR _ _)
    | some (.orRR _ _) | some (.xorRR _ _) | some (.bswap64 _) => true
    | some (.condBranch _ _) => false
    | some .nop | some (.movRR _ _) | some (.movImm64 _ _) | some (.notR _)
    | some (.vXorRR _ _) | some (.vAndRR _ _) | some (.vOrRR _ _) | some (.vZero _)
    | some (.vRol32x4 _ _) | some (.vRol64x2 _ _)
    | some (.loadMem _ _) | some (.storeMem _ _) =>
      checkExtFlagsDeadFrom prog fuel (pc + 1)

def checkExtSideCond (prog : List ExtRewriteInst) (off : Nat) (rule : ExtRewriteRule) : Bool :=
  checkExtNoInteriorJump prog off rule.pattern.length &&
  (if rule.flagsDeadAfter then
     checkExtFlagsDeadFrom prog (prog.length + 1) (off + rule.pattern.length)
   else true)

/-- Match one of the 24 certified extended rewrite rules (IDs 101–124) at the head of `suffix`. -/
def matchExtRulePrefix (ruleId : Nat) (suffix : List ExtRewriteInst) : Option ExtRewriteRule :=
  match ruleId with
  | 101 => match suffix with | .nop :: _ => some rule101_nop_elim | _ => none
  | 102 => match suffix with | .addImm r imm :: _ => if imm == 0#32 then some (rule102_add_zero_elim r) else none | _ => none
  | 103 => match suffix with | .subImm r imm :: _ => if imm == 0#32 then some (rule103_sub_zero_elim r) else none | _ => none
  | 104 => match suffix with | .orImm r imm :: _ => if imm == 0#32 then some (rule104_or_zero_elim r) else none | _ => none
  | 105 => match suffix with | .xorImm r imm :: _ => if imm == 0#32 then some (rule105_xor_zero_elim r) else none | _ => none
  | 106 => match suffix with | .shlImm8 r imm :: _ => if imm == 0 then some (rule106_shl_zero_elim r) else none | _ => none
  | 107 => match suffix with | .shrImm8 r imm :: _ => if imm == 0 then some (rule107_shr_zero_elim r) else none | _ => none
  | 108 => match suffix with | .xorRR r r' :: _ => if r == r' then some (rule108_xor_self_zero r) else none | _ => none
  | 109 => match suffix with | .subRR r r' :: _ => if r == r' then some (rule109_sub_self_zero r) else none | _ => none
  | 110 => match suffix with | .andRR r r' :: _ => if r == r' then some (rule110_and_self_elim r) else none | _ => none
  | 111 => match suffix with | .orRR r r' :: _ => if r == r' then some (rule111_or_self_elim r) else none | _ => none
  | 112 => match suffix with | .andImm r imm :: _ => if imm == 0#32 then some (rule112_and_zero_elim r) else none | _ => none
  | 113 => match suffix with | .movImm64 r imm :: _ => if imm == 0#64 then some (rule113_mov_imm_zero_canon r) else none | _ => none
  | 114 => match suffix with
           | .shlImm8 r c1 :: .shlImm8 r' c2 :: _ =>
             if h : r' = r ∧ c1.toNat + c2.toNat < 64 then some (rule114_shl_fuse r c1 c2 h.2) else none
           | _ => none
  | 115 => match suffix with
           | .shrImm8 r c1 :: .shrImm8 r' c2 :: _ =>
             if h : r' = r ∧ c1.toNat + c2.toNat < 64 then some (rule115_shr_fuse r c1 c2 h.2) else none
           | _ => none
  | 116 => match suffix with
           | .rol64 r c1 :: .rol64 r' c2 :: _ =>
             if r' == r then some (rule116_rol64_fuse r c1 c2) else none
           | _ => none
  | 117 => match suffix with
           | .notR r :: .notR r' :: _ =>
             if r' == r then some (rule117_double_not_cancel r) else none
           | _ => none
  | 118 => match suffix with
           | .addImm r c1 :: .addImm r' c2 :: _ =>
             if h : r' = r ∧ addImm32NoOverflow c1 c2 = true then
               some (rule118_add_imm_fuse r c1 c2 h.2)
             else none
           | _ => none
  | 119 => match suffix with
           | .xorImm r c1 :: .xorImm r' c2 :: _ =>
             if r' == r then some (rule119_xor_imm_fuse r c1 c2) else none
           | _ => none
  | 120 => match suffix with
           | .vXorRR v v' :: _ =>
             if v == v' then some (rule120_v_xor_self_zero v) else none
           | _ => none
  | 121 => match suffix with
           | .vRol32x4 v c1 :: .vRol32x4 v' c2 :: _ =>
             if v' == v then some (rule121_v_rol32x4_fuse v c1 c2) else none
           | _ => none
  | 122 => match suffix with
           | .vRol64x2 v c1 :: .vRol64x2 v' c2 :: _ =>
             if v' == v then some (rule122_v_rol64x2_fuse v c1 c2) else none
           | _ => none
  | 123 => match suffix with
           | .vAndRR v v' :: _ =>
             if v == v' then some (rule123_v_and_self_elim v) else none
           | _ => none
  | 124 => match suffix with
           | .vOrRR v v' :: _ =>
             if v == v' then some (rule124_v_or_self_elim v) else none
           | _ => none
  | _ => none

/-- Resolve any of the 24 certified extended rewrite rules (IDs 101–124) at `step.offset`. -/
def resolveExtRuleAt (prog : List ExtRewriteInst) (step : RewriteTraceStep) : Option ExtRewriteRule :=
  if decide (step.offset ≤ prog.length) then
    matchExtRulePrefix step.ruleId (prog.drop step.offset)
  else none

def checkExtStepValid (prog : List ExtRewriteInst) (step : RewriteTraceStep) : Bool :=
  match resolveExtRuleAt prog step with
  | none => false
  | some rule => checkExtSideCond prog step.offset rule

def applyExtRewriteStep (prog : List ExtRewriteInst) (step : RewriteTraceStep) :
    List ExtRewriteInst :=
  match resolveExtRuleAt prog step with
  | none => prog
  | some rule =>
    if checkExtSideCond prog step.offset rule then
      spliceExtAndRemap prog step.offset rule.pattern.length rule.replacement
    else prog

def checkExtRewriteTrace (prog : List ExtRewriteInst) : RewriteTrace → Bool
  | [] => true
  | step :: rest =>
    checkExtStepValid prog step && checkExtRewriteTrace (applyExtRewriteStep prog step) rest

def applyExtRewriteTrace (prog : List ExtRewriteInst) : RewriteTrace → List ExtRewriteInst
  | [] => prog
  | step :: rest => applyExtRewriteTrace (applyExtRewriteStep prog step) rest

/-! ### Decomposition, Indexing & Simulation Lemmas -/

private theorem drop_pat_decomp {prog pat rest : List ExtRewriteInst} {off : Nat}
    (hdrop : prog.drop off = pat ++ rest) :
    prog = prog.take off ++ pat ++ prog.drop (off + pat.length) := by
  have h1 : prog = prog.take off ++ prog.drop off := (List.take_append_drop off prog).symm
  have h2 : prog.drop (off + pat.length) = rest := by
    rw [← List.drop_drop, hdrop, List.drop_left]
  rw [h2, List.append_assoc, ← hdrop]; exact h1

private theorem matchExtRulePrefix_spec {ruleId : Nat} {suf : List ExtRewriteInst}
    {rule : ExtRewriteRule} (h : matchExtRulePrefix ruleId suf = some rule) :
    ∃ rest, suf = rule.pattern ++ rest := by
  unfold matchExtRulePrefix at h
  split at h
  all_goals
    try (cases h)
    try (
      split at h
      · try (injection h with hrule; subst hrule; exact ⟨_, rfl⟩)
        try (
          split at h
          · injection h with hrule; subst hrule
            first
            | (rename_i heq; simp only [beq_iff_eq] at heq; subst heq; exact ⟨_, rfl⟩)
            | (rename_i heq; rcases heq with ⟨rfl, _⟩; exact ⟨_, rfl⟩)
            | exact ⟨_, rfl⟩
          · cases h
        )
      · cases h
    )

private theorem resolveExtRuleAt_decomp {prog : List ExtRewriteInst} {step : RewriteTraceStep}
    {rule : ExtRewriteRule} (h : resolveExtRuleAt prog step = some rule) :
    step.offset ≤ prog.length ∧
    prog = prog.take step.offset ++ rule.pattern ++ prog.drop (step.offset + rule.pattern.length) := by
  unfold resolveExtRuleAt at h
  by_cases hle : step.offset ≤ prog.length
  · simp only [hle, decide_true, ↓reduceIte] at h
    obtain ⟨rest, hdrop⟩ := matchExtRulePrefix_spec h
    exact ⟨hle, drop_pat_decomp hdrop⟩
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem stepExtInst_bpc_state (bpc₁ bpc₂ : Nat) (ins : ExtRewriteInst) (s : ExtRWState) :
    (stepExtInst bpc₁ ins s).1 = (stepExtInst bpc₂ ins s).1 := by
  cases ins with
  | condBranch cc tgt =>
    simp only [stepExtInst]
    cases s.flags <;> rfl
  | _ => rfl

private theorem stepExtInst_pc_shift (bpc : Nat) (ins : ExtRewriteInst) (s : ExtRWState) (k : Nat)
    (hsl : isExtStraightLineInst ins = true) :
    (stepExtInst bpc ins { s with pc := s.pc + k }).1 =
    { (stepExtInst bpc ins s).1 with pc := (stepExtInst bpc ins s).1.pc + k } := by
  cases ins <;> simp [isExtStraightLineInst] at hsl <;>
    simp [stepExtInst, Nat.add_right_comm]

private theorem stepExtInst_preserves_not_halted_fault (bpc : Nat) (ins : ExtRewriteInst)
    (s : ExtRWState) (hsl : isExtStraightLineInst ins = true)
    (hh : s.halted = false) (hf : s.fault = false) :
    (stepExtInst bpc ins s).1.halted = false ∧
    (stepExtInst bpc ins s).1.fault = false ∧
    (stepExtInst bpc ins s).1.pc = s.pc + 1 := by
  cases ins <;> simp [isExtStraightLineInst] at hsl <;> simp [stepExtInst, hh, hf]

private theorem execExtWindow_pc (w : List ExtRewriteInst) :
    ∀ (s : ExtRWState), isExtStraightLineWindow w = true →
      s.halted = false → s.fault = false →
      (execExtWindow w s).halted = false ∧
      (execExtWindow w s).fault = false ∧
      (execExtWindow w s).pc = s.pc + w.length := by
  induction w with
  | nil => intro s _ hh hf; exact ⟨hh, hf, by simp [execExtWindow]⟩
  | cons ins rest ih =>
    intro s hsl hh hf
    simp only [isExtStraightLineWindow, List.all_cons, Bool.and_eq_true] at hsl
    have h1 := stepExtInst_preserves_not_halted_fault 0 ins s hsl.1 hh hf
    have h2 := ih (stepExtInst 0 ins s).1 hsl.2 h1.1 h1.2.1
    refine ⟨h2.1, h2.2.1, ?_⟩
    simp only [execExtWindow, List.length_cons]
    omega

private theorem execExt_run_window (prog pre w post : List ExtRewriteInst)
    (hprog : prog = pre ++ w ++ post)
    (hsl : isExtStraightLineWindow w = true) :
    ∀ (fuel : Nat) (s : ExtRWState) (sf : ExtRWState) (tr : List LeakEvent),
      s.halted = false → s.fault = false → s.pc = pre.length →
      execExt prog fuel s = some (sf, tr) →
      w.length ≤ fuel ∧
      ∃ trW trRest, tr = trW ++ trRest ∧
        execExt prog (fuel - w.length) (execExtWindow w s) = some (sf, trRest) := by
  induction w generalizing pre with
  | nil =>
    intro fuel s sf tr _ _ _ hex
    exact ⟨Nat.zero_le _, [], tr, rfl, by simpa [execExtWindow] using hex⟩
  | cons ins rest ih =>
    intro fuel s sf tr hh hf hpc hex
    simp only [isExtStraightLineWindow, List.all_cons, Bool.and_eq_true] at hsl
    cases fuel with
    | zero => simp [execExt, hh, hf] at hex
    | succ fuel' =>
      simp only [execExt, hf, hh, Bool.false_eq_true, ↓reduceIte] at hex
      have hget : prog[s.pc]? = some ins := by
        rw [hprog, hpc, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hstep : stepExt prog s = stepExtInst (extByteOffset prog s.pc) ins s := by
        simp [stepExt, hh, hf, hget]
      rw [hstep] at hex
      cases hrec : execExt prog fuel' (stepExtInst (extByteOffset prog s.pc) ins s).1 with
      | none => rw [hrec] at hex; cases hex
      | some p =>
        rw [hrec] at hex
        injection hex with hp
        have hp1 : p.1 = sf := congrArg Prod.fst hp
        have hp2 : (stepExtInst (extByteOffset prog s.pc) ins s).2 ++ p.2 = tr :=
          congrArg Prod.snd hp
        rw [stepExtInst_bpc_state (extByteOffset prog s.pc) 0 ins s] at hrec
        have hst1 := stepExtInst_preserves_not_halted_fault 0 ins s hsl.1 hh hf
        have hprog' : prog = (pre ++ [ins]) ++ rest ++ post := by
          simpa [List.append_assoc] using hprog
        have hpc' : (stepExtInst 0 ins s).1.pc = (pre ++ [ins]).length := by
          simp [hst1.2.2, hpc]
        have ⟨hlen, trW', trRest, htr', hrun⟩ :=
          ih (pre ++ [ins]) hprog' hsl.2 fuel' (stepExtInst 0 ins s).1 sf p.2
            hst1.1 hst1.2.1 hpc' (by rw [← hp1]; exact hrec)
        refine ⟨by simp; omega, (stepExtInst (extByteOffset prog s.pc) ins s).2 ++ trW', trRest, ?_, ?_⟩
        · rw [← hp2, htr', List.append_assoc]
        · simpa [execExtWindow, List.length_cons, Nat.succ_sub_succ_eq_sub] using hrun

private theorem execExt_prepend_window (prog pre w post : List ExtRewriteInst)
    (hprog : prog = pre ++ w ++ post)
    (hsl : isExtStraightLineWindow w = true) :
    ∀ (fuel : Nat) (s sf : ExtRWState) (trRest : List LeakEvent),
      s.halted = false → s.fault = false → s.pc = pre.length →
      execExt prog fuel (execExtWindow w s) = some (sf, trRest) →
      ∃ trW, execExt prog (w.length + fuel) s = some (sf, trW ++ trRest) := by
  induction w generalizing pre with
  | nil =>
    intro fuel s sf trRest _ _ _ hex
    exact ⟨[], by simpa [execExtWindow] using hex⟩
  | cons ins rest ih =>
    intro fuel s sf trRest hh hf hpc hex
    simp only [isExtStraightLineWindow, List.all_cons, Bool.and_eq_true] at hsl
    have hst1 := stepExtInst_preserves_not_halted_fault 0 ins s hsl.1 hh hf
    have hprog' : prog = (pre ++ [ins]) ++ rest ++ post := by
      simpa [List.append_assoc] using hprog
    have hpc' : (stepExtInst 0 ins s).1.pc = (pre ++ [ins]).length := by
      simp [hst1.2.2, hpc]
    obtain ⟨trW', hrun⟩ :=
      ih (pre ++ [ins]) hprog' hsl.2 fuel (stepExtInst 0 ins s).1 sf trRest
        hst1.1 hst1.2.1 hpc' hex
    have hget : prog[s.pc]? = some ins := by
      rw [hprog, hpc, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hstep : stepExt prog s = stepExtInst (extByteOffset prog s.pc) ins s := by
      simp [stepExt, hh, hf, hget]
    refine ⟨(stepExtInst (extByteOffset prog s.pc) ins s).2 ++ trW', ?_⟩
    have hadd : (ins :: rest).length + fuel = (rest.length + fuel) + 1 := by simp; omega
    rw [hadd]
    simp only [execExt, hf, hh, Bool.false_eq_true, ↓reduceIte, hstep]
    rw [stepExtInst_bpc_state (extByteOffset prog s.pc) 0 ins s, hrun]
    simp [List.append_assoc]

private theorem spliceExtAndRemap_getElem?_outside {prog : List ExtRewriteInst}
    {off oldLen : Nat} {rep : List ExtRewriteInst}
    (hoff : off ≤ prog.length) (hpos : 0 < oldLen)
    (_hdecomp : prog = prog.take off ++ (prog.drop off).take oldLen ++ prog.drop (off + oldLen))
    {pc : Nat} (hout : pc < off ∨ off + oldLen ≤ pc) :
    (spliceExtAndRemap prog off oldLen rep)[remapIndex off oldLen rep.length pc]? =
    (prog[pc]?).map (remapExtInst off oldLen rep.length) := by
  have hpreLen : (prog.take off).length = off := List.length_take_of_le hoff
  have hpreMapLen : ((prog.take off).map (remapExtInst off oldLen rep.length)).length = off := by
    rw [List.length_map, hpreLen]
  unfold spliceExtAndRemap
  rcases hout with hlt | hge
  · have hle : pc ≤ off := Nat.le_of_lt hlt
    simp only [remapIndex, hle, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
    rw [List.getElem?_map, List.getElem?_take_of_lt hlt]
  · have hnotle : ¬ (pc ≤ off) := by omega
    simp only [remapIndex, hnotle, ↓reduceIte]
    have hge2 : ((prog.take off).map (remapExtInst off oldLen rep.length) ++ rep).length ≤
        pc - oldLen + rep.length := by
      rw [List.length_append, hpreMapLen]; omega
    rw [List.getElem?_append_right hge2]
    have hidx : pc - oldLen + rep.length -
        ((prog.take off).map (remapExtInst off oldLen rep.length) ++ rep).length =
        pc - (off + oldLen) := by
      rw [List.length_append, hpreMapLen]; omega
    rw [hidx, List.getElem?_map, List.getElem?_drop]
    have hsum : off + oldLen + (pc - (off + oldLen)) = pc := by omega
    rw [hsum]

private theorem spliceExtAndRemap_getElem?_outside_pat {prog : List ExtRewriteInst}
    {off : Nat} {pat rep : List ExtRewriteInst}
    (hoff : off ≤ prog.length) (hpos : 0 < pat.length)
    (hdecomp : prog = prog.take off ++ pat ++ prog.drop (off + pat.length))
    {pc : Nat} (hout : pc < off ∨ off + pat.length ≤ pc) :
    (spliceExtAndRemap prog off pat.length rep)[remapIndex off pat.length rep.length pc]? =
    (prog[pc]?).map (remapExtInst off pat.length rep.length) := by
  have hpreLen : (prog.take off).length = off := List.length_take_of_le hoff
  have htake : (prog.drop off).take pat.length = pat := by
    have h1 : prog.drop off = pat ++ prog.drop (off + pat.length) := by
      conv => lhs; rw [hdecomp]
      rw [List.append_assoc]
      exact List.drop_left' hpreLen
    rw [h1, List.take_left]
  exact spliceExtAndRemap_getElem?_outside hoff hpos (by rw [htake]; exact hdecomp) hout

private theorem remapIndex_succ_outside {off oldLen newLen pc : Nat} (hpos : 0 < oldLen)
    (hout : pc < off ∨ off + oldLen ≤ pc) :
    remapIndex off oldLen newLen (pc + 1) = remapIndex off oldLen newLen pc + 1 := by
  unfold remapIndex
  rcases hout with hlt | hge
  · have h1 : pc + 1 ≤ off := by omega
    have h2 : pc ≤ off := by omega
    simp [h1, h2]
  · have h1 : ¬ (pc + 1 ≤ off) := by omega
    have h2 : ¬ (pc ≤ off) := by omega
    simp only [h1, h2, ↓reduceIte]
    omega

private theorem stepExtInst_outside_sim
    {b1 b2 off oldLen newLen : Nat} {ins : ExtRewriteInst} {s₁ s₂ : ExtRWState}
    (hpos : 0 < oldLen)
    (hh : s₁.halted = s₂.halted) (hf : s₁.fault = s₂.fault)
    (hr : s₁.regs = s₂.regs) (hv : s₁.vregs = s₂.vregs) (hm : s₁.mem = s₂.mem)
    (hflBranch : ∀ cc tgt, ins = .condBranch cc tgt → s₁.flags = s₂.flags)
    (hpc : remapIndex off oldLen newLen s₁.pc = s₂.pc)
    (hout : s₁.pc < off ∨ off + oldLen ≤ s₁.pc) :
    let s₁' := (stepExtInst b1 ins s₁).1
    let s₂' := (stepExtInst b2 (remapExtInst off oldLen newLen ins) s₂).1
    s₁'.halted = s₂'.halted ∧
    s₁'.fault = s₂'.fault ∧
    s₁'.regs = s₂'.regs ∧
    s₁'.vregs = s₂'.vregs ∧
    s₁'.mem = s₂'.mem ∧
    remapIndex off oldLen newLen s₁'.pc = s₂'.pc ∧
    (s₁.flags = s₂.flags → s₁'.flags = s₂'.flags) ∧
    (match ins with
     | .cmpRR _ _ | .movZero _ | .addImm _ _ | .subImm _ _ | .andImm _ _
     | .orImm _ _ | .xorImm _ _ | .shlImm8 _ _ | .shrImm8 _ _ | .rol64 _ _
     | .addRR _ _ | .subRR _ _ | .andRR _ _ | .orRR _ _ | .xorRR _ _
     | .bswap64 _ => s₁'.flags = s₂'.flags
     | _ => True) := by
  have hpcSucc : remapIndex off oldLen newLen (s₁.pc + 1) = s₂.pc + 1 := by
    rw [remapIndex_succ_outside hpos hout, hpc]
  cases ins with
  | condBranch cc tgt =>
    have hflEq : s₁.flags = s₂.flags := hflBranch cc tgt rfl
    simp only [stepExtInst, remapExtInst, hflEq]
    cases hflags : s₂.flags with
    | none => exact ⟨hh, rfl, hr, hv, hm, hpc, fun _ => rfl, trivial⟩
    | some fl =>
      refine ⟨hh, hf, hr, hv, hm, ?_, fun _ => rfl, trivial⟩
      simp only
      cases evalCond cc fl with
      | false => exact hpcSucc
      | true  => rfl
  | ret =>
    exact ⟨rfl, hf, hr, hv, hm, hpc, fun h => h, trivial⟩
  | _ =>
    simp [stepExtInst, remapExtInst, hr, hv, hm, hh, hf, hpcSucc]

private theorem applyExtRewriteStep_length_le (prog : List ExtRewriteInst)
    (step : RewriteTraceStep) :
    (applyExtRewriteStep prog step).length ≤ prog.length := by
  unfold applyExtRewriteStep
  cases hres : resolveExtRuleAt prog step with
  | none => exact Nat.le_refl _
  | some rule =>
    simp only
    cases hside : checkExtSideCond prog step.offset rule with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      obtain ⟨_, hdecomp⟩ := resolveExtRuleAt_decomp hres
      have horig : prog.length =
          (prog.take step.offset).length + rule.pattern.length +
          (prog.drop (step.offset + rule.pattern.length)).length := by
        conv => lhs; rw [hdecomp]
        simp [Nat.add_assoc]
      have hnew : (spliceExtAndRemap prog step.offset rule.pattern.length rule.replacement).length =
          (prog.take step.offset).length + rule.replacement.length +
          (prog.drop (step.offset + rule.pattern.length)).length := by
        simp [spliceExtAndRemap, Nat.add_assoc]
      have hle := rule.lenLe
      omega

private theorem applyExtRewriteStep_bytes_le (prog : List ExtRewriteInst)
    (step : RewriteTraceStep) :
    extBytesLen (applyExtRewriteStep prog step) ≤ extBytesLen prog := by
  unfold applyExtRewriteStep
  cases hres : resolveExtRuleAt prog step with
  | none => exact Nat.le_refl _
  | some rule =>
    simp only
    cases hside : checkExtSideCond prog step.offset rule with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      obtain ⟨_, hdecomp⟩ := resolveExtRuleAt_decomp hres
      have horig : extBytesLen prog =
          extBytesLen (prog.take step.offset) + extBytesLen rule.pattern +
          extBytesLen (prog.drop (step.offset + rule.pattern.length)) := by
        conv => lhs; rw [hdecomp]
        rw [extBytesLen_append, extBytesLen_append]
      have hnew : extBytesLen (spliceExtAndRemap prog step.offset rule.pattern.length rule.replacement) =
          extBytesLen (prog.take step.offset) + extBytesLen rule.replacement +
          extBytesLen (prog.drop (step.offset + rule.pattern.length)) := by
        unfold spliceExtAndRemap
        rw [extBytesLen_append, extBytesLen_append, extBytesLen_map_remap, extBytesLen_map_remap]
      have hle := rule.bytesLe
      omega

private theorem singleStepExt_sim
    {prog : List ExtRewriteInst} {step : RewriteTraceStep} {rule : ExtRewriteRule}
    (hres : resolveExtRuleAt prog step = some rule)
    (hside : checkExtSideCond prog step.offset rule = true) :
    let newProg := spliceExtAndRemap prog step.offset rule.pattern.length rule.replacement
    ∀ (fuel : Nat) (s₁ s₂ : ExtRWState) (flagsOk : Bool),
      s₁.halted = s₂.halted →
      s₁.fault = s₂.fault →
      s₁.regs = s₂.regs →
      s₁.vregs = s₂.vregs →
      s₁.mem = s₂.mem →
      (flagsOk = true → s₁.flags = s₂.flags) →
      (flagsOk = false →
        step.offset + rule.pattern.length ≤ s₁.pc ∧
        ∃ k, checkExtFlagsDeadFrom prog k s₁.pc = true) →
      remapIndex step.offset rule.pattern.length rule.replacement.length s₁.pc = s₂.pc →
      (s₁.pc ≤ step.offset ∨ step.offset + rule.pattern.length ≤ s₁.pc) →
      ∀ (sf₁ : ExtRWState) (tr₁ : List LeakEvent),
        execExt prog fuel s₁ = some (sf₁, tr₁) →
        ∃ (sf₂ : ExtRWState) (tr₂ : List LeakEvent),
          execExt newProg fuel s₂ = some (sf₂, tr₂) ∧
          ExtFunctionalEquiv sf₁ sf₂ := by
  intro newProg
  obtain ⟨hoff, hdecomp⟩ := resolveExtRuleAt_decomp hres
  have hpreLen : (prog.take step.offset).length = step.offset := List.length_take_of_le hoff
  have hnewDecomp : newProg =
      (prog.take step.offset).map (remapExtInst step.offset rule.pattern.length rule.replacement.length) ++
      rule.replacement ++
      (prog.drop (step.offset + rule.pattern.length)).map
        (remapExtInst step.offset rule.pattern.length rule.replacement.length) := rfl
  have hnewPreLen :
      ((prog.take step.offset).map
        (remapExtInst step.offset rule.pattern.length rule.replacement.length)).length =
      step.offset := by simp only [List.length_map, hpreLen]
  unfold checkExtSideCond at hside
  simp only [Bool.and_eq_true] at hside
  rcases hside with ⟨hNoJumpAll, hFlagsCheck⟩
  have hNoJumpAt : ∀ (pc : Nat) (ins : ExtRewriteInst), prog[pc]? = some ins →
      match ins with
      | .condBranch _ tgt => tgt ≤ step.offset ∨ step.offset + rule.pattern.length ≤ tgt
      | _ => True := by
    intro pc ins hget
    have hmem : ins ∈ prog := List.mem_of_getElem? hget
    have hall := List.all_eq_true.mp hNoJumpAll ins hmem
    cases ins with
    | condBranch cc tgt => exact of_decide_eq_true hall
    | _ => trivial
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s₁ s₂ flagsOk hh hf hr hv hm hflTrue hflFalse hpc hLoc sf₁ tr₁ hex₁
    by_cases hfault : s₁.fault = true
    · cases fuel with
      | zero => simp [execExt, hfault] at hex₁
      | succ _ => simp [execExt, hfault] at hex₁
    have hf1 : s₁.fault = false := Bool.eq_false_iff.mpr hfault
    have hf2 : s₂.fault = false := hf.symm.trans hf1
    by_cases hhalt : s₁.halted = true
    · have hh2 : s₂.halted = true := hh.symm.trans hhalt
      have hsf1 : sf₁ = s₁ := by
        cases fuel with
        | zero => simp [execExt, hhalt, hf1] at hex₁; exact hex₁.1.symm
        | succ _ => simp [execExt, hhalt, hf1] at hex₁; exact hex₁.1.symm
      subst hsf1
      have hex₂ : execExt newProg fuel s₂ = some (s₂, []) := by
        cases fuel with
        | zero => simp [execExt, hh2, hf2]
        | succ _ => simp [execExt, hh2, hf2]
      exact ⟨s₂, [], hex₂, hhalt, hh2, hf1, hf2, by rw [hr], hv.symm, hm.symm, fun r _ => by rw [hr]⟩
    have hh1 : s₁.halted = false := Bool.eq_false_iff.mpr hhalt
    have hh2 : s₂.halted = false := hh.symm.trans hh1
    by_cases hAtOff : s₁.pc = step.offset
    · have hflOkTrue : flagsOk = true := by
        cases hfo : flagsOk with
        | true => rfl
        | false =>
          have ⟨hge, _⟩ := hflFalse hfo
          have hpos := rule.patNonEmpty
          omega
      have hflEq : s₁.flags = s₂.flags := hflTrue hflOkTrue
      have hs2pc : s₂.pc = step.offset := by rw [← hpc, hAtOff]; simp [remapIndex]
      have hrun₁ := execExt_run_window prog (prog.take step.offset) rule.pattern
        (prog.drop (step.offset + rule.pattern.length)) hdecomp rule.patStraightLine
        fuel s₁ sf₁ tr₁ hh1 hf1 (by rw [hAtOff, hpreLen]) hex₁
      rcases hrun₁ with ⟨hlenFuel, trW1, trRest1, _, hexRest1⟩
      have hwinSound := rule.sound s₁ s₂ hh1 hf1 hh2 hf2 hr hv hm (fun _ => hflEq)
      rcases hwinSound with ⟨hh1', hf1', hh2', hf2', hr', hv', hm', hfl'⟩
      have hpc1' : (execExtWindow rule.pattern s₁).pc = step.offset + rule.pattern.length := by
        have := (execExtWindow_pc rule.pattern s₁ rule.patStraightLine hh1 hf1).2.2
        rw [this, hAtOff]
      have hpc2' : (execExtWindow rule.replacement s₂).pc = step.offset + rule.replacement.length := by
        have := (execExtWindow_pc rule.replacement s₂ rule.repStraightLine hh2 hf2).2.2
        rw [this, hs2pc]
      have hremap' : remapIndex step.offset rule.pattern.length rule.replacement.length
          (execExtWindow rule.pattern s₁).pc = (execExtWindow rule.replacement s₂).pc := by
        rw [hpc1', hpc2']
        have hpos := rule.patNonEmpty
        have hnotle : ¬ (step.offset + rule.pattern.length ≤ step.offset) := by omega
        simp [remapIndex, hnotle]
      have hfuelLt : fuel - rule.pattern.length < fuel := by
        have hpos := rule.patNonEmpty; omega
      let nextFlagsOk : Bool := !rule.flagsDeadAfter
      have hnextFlTrue : nextFlagsOk = true →
          (execExtWindow rule.pattern s₁).flags = (execExtWindow rule.replacement s₂).flags := by
        intro hnf
        have hfd : rule.flagsDeadAfter = false := by
          cases h : rule.flagsDeadAfter <;> simp [nextFlagsOk, h] at hnf ⊢
        exact hfl' hfd
      have hnextFlFalse : nextFlagsOk = false →
          step.offset + rule.pattern.length ≤ (execExtWindow rule.pattern s₁).pc ∧
          ∃ k, checkExtFlagsDeadFrom prog k (execExtWindow rule.pattern s₁).pc = true := by
        intro hnf
        have hfd : rule.flagsDeadAfter = true := by
          cases h : rule.flagsDeadAfter <;> simp [nextFlagsOk, h] at hnf ⊢
        rw [hfd] at hFlagsCheck
        refine ⟨by omega, prog.length + 1, ?_⟩
        rw [hpc1']; exact hFlagsCheck
      have hih := ih (fuel - rule.pattern.length) hfuelLt
        (execExtWindow rule.pattern s₁) (execExtWindow rule.replacement s₂) nextFlagsOk
        (hh1'.trans hh2'.symm) (hf1'.trans hf2'.symm) hr' hv' hm'
        hnextFlTrue hnextFlFalse hremap' (Or.inr (by omega)) sf₁ trRest1 hexRest1
      rcases hih with ⟨sf₂, trRest2, hexRest2, hequiv⟩
      obtain ⟨trW2, hex₂⟩ := execExt_prepend_window newProg
        ((prog.take step.offset).map (remapExtInst step.offset rule.pattern.length rule.replacement.length))
        rule.replacement
        ((prog.drop (step.offset + rule.pattern.length)).map
          (remapExtInst step.offset rule.pattern.length rule.replacement.length))
        hnewDecomp rule.repStraightLine (fuel - rule.pattern.length) s₂ sf₂ trRest2
        hh2 hf2 (by rw [hs2pc, hnewPreLen]) hexRest2
      have hfuelLe : rule.replacement.length + (fuel - rule.pattern.length) ≤ fuel := by
        have := rule.lenLe; omega
      exact ⟨sf₂, trW2 ++ trRest2, execExt_fuel_mono newProg hfuelLe hex₂, hequiv⟩
    · have hOut : s₁.pc < step.offset ∨ step.offset + rule.pattern.length ≤ s₁.pc := by
        rcases hLoc with hle | hge
        · exact Or.inl (by omega)
        · exact Or.inr hge
      cases fuel with
      | zero => simp [execExt, hh1, hf1] at hex₁
      | succ fuel' =>
        simp only [execExt, hf1, hh1, Bool.false_eq_true, ↓reduceIte] at hex₁
        have hget₂ : newProg[s₂.pc]? =
            (prog[s₁.pc]?).map (remapExtInst step.offset rule.pattern.length rule.replacement.length) := by
          rw [← hpc]
          exact spliceExtAndRemap_getElem?_outside_pat hoff rule.patNonEmpty hdecomp hOut
        cases hget₁ : prog[s₁.pc]? with
        | none =>
          simp only [stepExt, hh1, hf1, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hget₁] at hex₁
          cases fuel' with
          | zero => simp [execExt] at hex₁
          | succ _ => simp [execExt] at hex₁
        | some ins =>
          rw [hget₁] at hget₂
          have hflForBranch : ∀ cc tgt, ins = .condBranch cc tgt → s₁.flags = s₂.flags := by
            intro cc tgt heq
            subst heq
            cases hfo : flagsOk with
            | true => exact hflTrue hfo
            | false =>
              obtain ⟨_, k, hk⟩ := hflFalse hfo
              cases k with
              | zero => simp [checkExtFlagsDeadFrom] at hk
              | succ k' => simp [checkExtFlagsDeadFrom, hget₁] at hk
          have hsim := stepExtInst_outside_sim
            (b1 := extByteOffset prog s₁.pc) (b2 := extByteOffset newProg s₂.pc)
            rule.patNonEmpty (hh1.trans hh2.symm) (hf1.trans hf2.symm) hr hv hm hflForBranch hpc hOut
          rcases hsim with ⟨hh', hf', hr', hv', hm', hpc', hflKeep, hflReset⟩
          have hst₁ : (stepExt prog s₁).1 = (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1 := by
            simp [stepExt, hh1, hf1, hget₁]
          have hst₂ : (stepExt newProg s₂).1 =
              (stepExtInst (extByteOffset newProg s₂.pc)
                (remapExtInst step.offset rule.pattern.length rule.replacement.length ins) s₂).1 := by
            simp [stepExt, hh2, hf2, hget₂]
          rcases hstep1 : stepExt prog s₁ with ⟨s₁', evs₁⟩
          have hs1'eq : s₁' = (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1 :=
            (congrArg Prod.fst hstep1).symm.trans hst₁
          simp only [hstep1] at hex₁
          cases hrec₁ : execExt prog fuel' s₁' with
          | none => rw [hrec₁] at hex₁; cases hex₁
          | some p =>
            rw [hrec₁] at hex₁
            injection hex₁ with hp
            rcases p with ⟨pf, ptr⟩
            have hp1 : pf = sf₁ := congrArg Prod.fst hp
            subst hp1
            subst hs1'eq
            have hLoc' : (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1.pc ≤ step.offset ∨
                step.offset + rule.pattern.length ≤ (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1.pc := by
              have hnj := hNoJumpAt s₁.pc ins hget₁
              cases ins with
              | condBranch cc tgt =>
                simp only [stepExtInst]
                cases s₁.flags with
                | none =>
                  simp only
                  rcases hOut with h | h
                  · exact Or.inl (by omega)
                  · exact Or.inr h
                | some fl =>
                  simp only
                  cases evalCond cc fl with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases hOut with h | h
                    · exact Or.inl (by omega)
                    · exact Or.inr (by omega)
                  | true => simp only [↓reduceIte]; exact hnj
              | ret =>
                simp only [stepExtInst]
                rcases hOut with h | h
                · exact Or.inl (by omega)
                · exact Or.inr h
              | _ =>
                simp only [stepExtInst]
                rcases hOut with h | h
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
            let nextFlagsOk : Bool :=
              match ins with
              | .cmpRR _ _ | .movZero _ | .addImm _ _ | .subImm _ _ | .andImm _ _
              | .orImm _ _ | .xorImm _ _ | .shlImm8 _ _ | .shrImm8 _ _ | .rol64 _ _
              | .addRR _ _ | .subRR _ _ | .andRR _ _ | .orRR _ _ | .xorRR _ _
              | .bswap64 _ => true
              | _ => flagsOk
            have hnextFlTrue : nextFlagsOk = true →
                (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1.flags =
                (stepExtInst (extByteOffset newProg s₂.pc)
                  (remapExtInst step.offset rule.pattern.length rule.replacement.length ins) s₂).1.flags := by
              intro hnf
              cases ins with
              | cmpRR _ _ | movZero _ | addImm _ _ | subImm _ _ | andImm _ _
              | orImm _ _ | xorImm _ _ | shlImm8 _ _ | shrImm8 _ _ | rol64 _ _
              | addRR _ _ | subRR _ _ | andRR _ _ | orRR _ _ | xorRR _ _
              | bswap64 _ => exact hflReset
              | _ => exact hflKeep (hflTrue hnf)
            have hnextFlFalse : nextFlagsOk = false →
                step.offset + rule.pattern.length ≤ (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1.pc ∧
                ∃ k, checkExtFlagsDeadFrom prog k (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1.pc = true := by
              intro hnf
              cases ins with
              | cmpRR _ _ | movZero _ | addImm _ _ | subImm _ _ | andImm _ _
              | orImm _ _ | xorImm _ _ | shlImm8 _ _ | shrImm8 _ _ | rol64 _ _
              | addRR _ _ | subRR _ _ | andRR _ _ | orRR _ _ | xorRR _ _
              | bswap64 _ => simp [nextFlagsOk] at hnf
              | condBranch _ _ =>
                obtain ⟨_, k, hk⟩ := hflFalse hnf
                cases k with
                | zero => simp [checkExtFlagsDeadFrom] at hk
                | succ k' => simp [checkExtFlagsDeadFrom, hget₁] at hk
              | ret =>
                obtain ⟨hge, k, hk⟩ := hflFalse hnf
                exact ⟨hge, k, hk⟩
              | nop | movRR _ _ | movImm64 _ _ | notR _
              | vXorRR _ _ | vAndRR _ _ | vOrRR _ _ | vZero _
              | vRol32x4 _ _ | vRol64x2 _ _ | loadMem _ _ | storeMem _ _ =>
                obtain ⟨hge, k, hk⟩ := hflFalse hnf
                cases k with
                | zero => simp [checkExtFlagsDeadFrom] at hk
                | succ k' =>
                  simp only [checkExtFlagsDeadFrom, hget₁] at hk
                  exact ⟨by simp [stepExtInst]; omega, k', hk⟩
            have hih := ih fuel' (Nat.lt_succ_self fuel')
              (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1
              (stepExtInst (extByteOffset newProg s₂.pc)
                (remapExtInst step.offset rule.pattern.length rule.replacement.length ins) s₂).1
              nextFlagsOk hh' hf' hr' hv' hm' hnextFlTrue hnextFlFalse hpc' hLoc' pf ptr hrec₁
            rcases hih with ⟨sf₂, tr₂', hex₂', hequiv⟩
            rcases hstep2 : stepExt newProg s₂ with ⟨s₂', evs₂⟩
            have hs2'eq : s₂' = (stepExtInst (extByteOffset newProg s₂.pc)
                (remapExtInst step.offset rule.pattern.length rule.replacement.length ins) s₂).1 :=
              (congrArg Prod.fst hstep2).symm.trans hst₂
            refine ⟨sf₂, evs₂ ++ tr₂', ?_, hequiv⟩
            simp only [execExt, hf2, hh2, Bool.false_eq_true, ↓reduceIte, hstep2, hs2'eq, hex₂']

private theorem execExt_halted_not_fault (prog : List ExtRewriteInst) :
    ∀ (f : Nat) (s sf : ExtRWState) (evs : List LeakEvent),
      execExt prog f s = some (sf, evs) → sf.halted = true ∧ sf.fault = false := by
  intro f
  induction f with
  | zero =>
    intro s sf evs hex
    simp only [execExt] at hex
    cases hh : s.halted <;> cases hf : s.fault <;> simp [hh, hf] at hex
    rw [← hex.1]; exact ⟨hh, hf⟩
  | succ f' ih =>
    intro s sf evs hex
    simp only [execExt] at hex
    cases hf : s.fault <;> simp [hf] at hex
    cases hh : s.halted <;> simp [hh] at hex
    · cases hrec : execExt prog f' (stepExt prog s).1 with
      | none => rw [hrec] at hex; cases hex
      | some p =>
        rw [hrec] at hex
        injection hex with hp
        have hp1 : p.1 = sf := congrArg Prod.fst hp
        rw [← hp1]
        exact ih (stepExt prog s).1 p.1 p.2 hrec
    · rw [← hex.1]; exact ⟨hh, hf⟩

theorem applyExtRewriteStep_sound (prog : List ExtRewriteInst) (step : RewriteTraceStep)
    (hvalid : checkExtStepValid prog step = true) :
    (applyExtRewriteStep prog step).length ≤ prog.length ∧
    extBytesLen (applyExtRewriteStep prog step) ≤ extBytesLen prog ∧
    ∀ (fuel : Nat) (regs0 : RegFile) (vregs0 : VRegFile) (mem0 : Mem)
      (sf₁ : ExtRWState) (tr₁ : List LeakEvent),
      execExt prog fuel (mkInitExtState regs0 vregs0 mem0) = some (sf₁, tr₁) →
      ∃ (sf₂ : ExtRWState) (tr₂ : List LeakEvent),
        execExt (applyExtRewriteStep prog step) fuel (mkInitExtState regs0 vregs0 mem0) = some (sf₂, tr₂) ∧
        ExtFunctionalEquiv sf₁ sf₂ := by
  refine ⟨applyExtRewriteStep_length_le prog step, applyExtRewriteStep_bytes_le prog step, ?_⟩
  unfold checkExtStepValid at hvalid
  cases hres : resolveExtRuleAt prog step with
  | none => rw [hres] at hvalid; cases hvalid
  | some rule =>
    rw [hres] at hvalid
    have happ : applyExtRewriteStep prog step =
        spliceExtAndRemap prog step.offset rule.pattern.length rule.replacement := by
      simp [applyExtRewriteStep, hres, hvalid]
    rw [happ]
    intro fuel regs0 vregs0 mem0 sf₁ tr₁ hex₁
    exact singleStepExt_sim hres hvalid fuel
      (mkInitExtState regs0 vregs0 mem0) (mkInitExtState regs0 vregs0 mem0) true
      rfl rfl rfl rfl rfl (fun _ => rfl) (fun h => Bool.noConfusion h)
      (by simp [mkInitExtState, remapIndex]) (Or.inl (Nat.zero_le _)) sf₁ tr₁ hex₁

/-- **Compositional Extended Trace Soundness (`replayExtRewriteTrace_sound`)**:
    For ANY valid trace over the 24 extended scalar + packed-SIMD rewrite rules:
    1. Monotonically non-increasing instruction count.
    2. Monotonically non-increasing encoded byte length.
    3. Exact functional equivalence (`rax`, all System V preserved GPRs, all 128-bit vector
       registers `v0..v3`, and `mem`) for arbitrary explicit `(regs0, vregs0, mem0)`. -/
theorem replayExtRewriteTrace_sound (prog : List ExtRewriteInst) (tr : RewriteTrace)
    (hvalid : checkExtRewriteTrace prog tr = true) :
    (applyExtRewriteTrace prog tr).length ≤ prog.length ∧
    extBytesLen (applyExtRewriteTrace prog tr) ≤ extBytesLen prog ∧
    ∀ (fuel : Nat) (regs0 : RegFile) (vregs0 : VRegFile) (mem0 : Mem)
      (sf₁ : ExtRWState) (evs₁ : List LeakEvent),
      execExt prog fuel (mkInitExtState regs0 vregs0 mem0) = some (sf₁, evs₁) →
      ∃ (sf₂ : ExtRWState) (evs₂ : List LeakEvent),
        execExt (applyExtRewriteTrace prog tr) fuel (mkInitExtState regs0 vregs0 mem0) = some (sf₂, evs₂) ∧
        ExtFunctionalEquiv sf₁ sf₂ := by
  induction tr generalizing prog with
  | nil =>
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
    intro fuel regs0 vregs0 mem0 sf₁ evs₁ hex₁
    have hhalt := execExt_halted_not_fault prog fuel (mkInitExtState regs0 vregs0 mem0) sf₁ evs₁ hex₁
    exact ⟨sf₁, evs₁, hex₁, ExtFunctionalEquiv.refl hhalt.1 hhalt.2⟩
  | cons step rest ih =>
    simp only [checkExtRewriteTrace, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hstep, hrest⟩
    have hs1 := applyExtRewriteStep_sound prog step hstep
    rcases hs1 with ⟨hlen1, hbytes1, hsem1⟩
    have hs2 := ih (applyExtRewriteStep prog step) hrest
    rcases hs2 with ⟨hlen2, hbytes2, hsem2⟩
    refine ⟨Nat.le_trans hlen2 hlen1, Nat.le_trans hbytes2 hbytes1, ?_⟩
    intro fuel regs0 vregs0 mem0 sf₁ evs₁ hex₁
    obtain ⟨sfMid, evsMid, hexMid, heq1⟩ := hsem1 fuel regs0 vregs0 mem0 sf₁ evs₁ hex₁
    obtain ⟨sf₂, evs₂, hex₂, heq2⟩ := hsem2 fuel regs0 vregs0 mem0 sfMid evsMid hexMid
    exact ⟨sf₂, evs₂, hex₂, ExtFunctionalEquiv.trans heq1 heq2⟩

/-! ============================================================================
    SECTION 4: Separate Constant-Time Verification Gate (`checkExtProgramCT_sound`)
    ============================================================================ -/

structure ExtCTTaintState where
  regTaint   : Gpr → Taint
  vregTaint  : VReg → Taint
  flagsTaint : Taint
  memTaint   : Taint

def updateVTaint (f : VReg → Taint) (v : VReg) (t : Taint) : VReg → Taint :=
  fun r => if r == v then t else f r

private theorem updateVTaint_eq (f : VReg → Taint) (v : VReg) (t : Taint) :
    updateVTaint f v t v = t := by simp [updateVTaint]

private theorem updateVTaint_ne (f : VReg → Taint) {v r : VReg} (t : Taint) (h : r ≠ v) :
    updateVTaint f v t r = f r := by simp [updateVTaint, beq_false_of_ne h]

def ExtCTTaintState.join (a b : ExtCTTaintState) : ExtCTTaintState :=
  { regTaint   := fun g => Taint.join (a.regTaint g) (b.regTaint g)
    vregTaint  := fun v => Taint.join (a.vregTaint v) (b.vregTaint v)
    flagsTaint := Taint.join a.flagsTaint b.flagsTaint
    memTaint   := Taint.join a.memTaint b.memTaint }

def ExtCTTaintState.leq (a b : ExtCTTaintState) : Bool :=
  allGprs.all (fun g => Taint.leq (a.regTaint g) (b.regTaint g)) &&
  allVRegs.all (fun v => Taint.leq (a.vregTaint v) (b.vregTaint v)) &&
  Taint.leq a.flagsTaint b.flagsTaint &&
  Taint.leq a.memTaint b.memTaint

def stepExtCTTaint (ins : ExtRewriteInst) (ts : ExtCTTaintState) : Option ExtCTTaintState :=
  match ins with
  | .nop | .notR _ | .vRol32x4 _ _ | .vRol64x2 _ _ | .ret => some ts
  | .movRR dst src =>
    some { ts with regTaint := updateTaint ts.regTaint dst (ts.regTaint src) }
  | .movZero dst =>
    some { ts with regTaint := updateTaint ts.regTaint dst .pub, flagsTaint := .pub }
  | .movImm64 dst _ =>
    some { ts with regTaint := updateTaint ts.regTaint dst .pub }
  | .addImm _ _ | .subImm _ _ | .andImm _ _ | .orImm _ _ | .xorImm _ _
  | .shlImm8 _ _ | .shrImm8 _ _ | .rol64 _ _ | .bswap64 _ =>
    some { ts with flagsTaint := .pub }
  | .addRR dst src | .subRR dst src | .andRR dst src | .orRR dst src | .xorRR dst src =>
    some { ts with
      regTaint   := updateTaint ts.regTaint dst (Taint.join (ts.regTaint dst) (ts.regTaint src))
      flagsTaint := .pub }
  | .vXorRR dst src | .vAndRR dst src | .vOrRR dst src =>
    some { ts with
      vregTaint := updateVTaint ts.vregTaint dst (Taint.join (ts.vregTaint dst) (ts.vregTaint src)) }
  | .vZero dst =>
    some { ts with vregTaint := updateVTaint ts.vregTaint dst .pub }
  | .loadMem dst addrReg =>
    if ts.regTaint addrReg == .sec then none
    else some { ts with regTaint := updateTaint ts.regTaint dst ts.memTaint }
  | .storeMem addrReg valReg =>
    if ts.regTaint addrReg == .sec then none
    else some { ts with memTaint := Taint.join ts.memTaint (ts.regTaint valReg) }
  | .cmpRR lhs rhs =>
    some { ts with flagsTaint := Taint.join (ts.regTaint lhs) (ts.regTaint rhs) }
  | .condBranch _ _ =>
    if ts.flagsTaint == .sec then none
    else some ts

def setExtCTEntry (tbl : List (Option ExtCTTaintState)) (idx : Nat) (ts : ExtCTTaintState) :
    List (Option ExtCTTaintState) :=
  match tbl[idx]? with
  | none => tbl
  | some none => tbl.set idx (some ts)
  | some (some old) => tbl.set idx (some (ExtCTTaintState.join old ts))

def propagateExtCTOnce (prog : List ExtRewriteInst) (tbl : List (Option ExtCTTaintState)) :
    List (Option ExtCTTaintState) :=
  (List.range prog.length).foldl (fun acc pc =>
    match acc[pc]?, prog[pc]? with
    | some (some ts), some ins =>
      match stepExtCTTaint ins ts with
      | none => acc
      | some ts' =>
        match ins with
        | .ret => acc
        | .condBranch _ tgt => setExtCTEntry (setExtCTEntry acc tgt ts') (pc + 1) ts'
        | _ => setExtCTEntry acc (pc + 1) ts'
    | _, _ => acc) tbl

def computeExtCTTable (prog : List ExtRewriteInst) (initTaint : ExtCTTaintState) :
    List (Option ExtCTTaintState) :=
  let tbl0 := setExtCTEntry (List.replicate prog.length none) 0 initTaint
  let rec loop : Nat → List (Option ExtCTTaintState) → List (Option ExtCTTaintState)
    | 0, t => t
    | n + 1, t => loop n (propagateExtCTOnce prog t)
  loop (prog.length + 22) tbl0

def checkExtCTEdge (tbl : List (Option ExtCTTaintState)) (dst : Nat) (ts' : ExtCTTaintState) :
    Bool :=
  match tbl[dst]? with
  | some (some tsDst) => ExtCTTaintState.leq ts' tsDst
  | _ => false

def verifyExtCTTable (prog : List ExtRewriteInst) (initTaint : ExtCTTaintState)
    (tbl : List (Option ExtCTTaintState)) : Bool :=
  (tbl.length == prog.length) &&
  decide (0 < prog.length) &&
  checkExtCTEdge tbl 0 initTaint &&
  (List.range prog.length).all fun pc =>
    match tbl[pc]? with
    | none => false
    | some none => true
    | some (some ts) =>
      match prog[pc]? with
      | none => false
      | some ins =>
        match stepExtCTTaint ins ts with
        | none => false
        | some ts' =>
          match ins with
          | .ret => true
          | .condBranch _ tgt =>
            checkExtCTEdge tbl tgt ts' && checkExtCTEdge tbl (pc + 1) ts'
          | _ => checkExtCTEdge tbl (pc + 1) ts'

/-- Separate constant-time gate over `ExtRewriteInst` programs. -/
def checkExtProgramCT (prog : List ExtRewriteInst) (initTaint : ExtCTTaintState) : Bool :=
  verifyExtCTTable prog initTaint (computeExtCTTable prog initTaint)

def ExtPubAgree (ts : ExtCTTaintState) (s₁ s₂ : ExtRWState) : Prop :=
  s₁.pc = s₂.pc ∧
  s₁.halted = s₂.halted ∧
  s₁.fault = s₂.fault ∧
  (∀ g : Gpr, ts.regTaint g = .pub → s₁.regs g = s₂.regs g) ∧
  (∀ v : VReg, ts.vregTaint v = .pub → s₁.vregs v = s₂.vregs v) ∧
  (ts.flagsTaint = .pub → s₁.flags = s₂.flags) ∧
  (ts.memTaint = .pub → s₁.mem = s₂.mem)

private theorem mem_allGprs_ext (g : Gpr) : g ∈ allGprs := by
  cases g <;> decide

private theorem extTaint_join_pub_iff {a b : Taint} :
    Taint.join a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [Taint.join]

private theorem extPubAgree_mono {ts₁ ts₂ : ExtCTTaintState} {s₁ s₂ : ExtRWState}
    (hle : ExtCTTaintState.leq ts₁ ts₂ = true) (h : ExtPubAgree ts₁ s₁ s₂) :
    ExtPubAgree ts₂ s₁ s₂ := by
  unfold ExtCTTaintState.leq at hle
  simp only [Bool.and_eq_true] at hle
  rcases hle with ⟨⟨⟨hregs, hvregs⟩, hfl⟩, hmem⟩
  rcases h with ⟨hpc, hh, hf, hr, hv, hflg, hm⟩
  refine ⟨hpc, hh, hf, ?_, ?_, ?_, ?_⟩
  · intro g hg
    have hall := List.all_eq_true.mp hregs g (mem_allGprs_ext g)
    have h1 : ts₁.regTaint g = .pub := by
      rw [hg] at hall; cases h' : ts₁.regTaint g <;> simp [Taint.leq, h'] at hall ⊢
    exact hr g h1
  · intro v hvg
    have hall := List.all_eq_true.mp hvregs v (mem_allVRegs v)
    have h1 : ts₁.vregTaint v = .pub := by
      rw [hvg] at hall; cases h' : ts₁.vregTaint v <;> simp [Taint.leq, h'] at hall ⊢
    exact hv v h1
  · intro hfg
    have h1 : ts₁.flagsTaint = .pub := by
      rw [hfg] at hfl; cases h' : ts₁.flagsTaint <;> simp [Taint.leq, h'] at hfl ⊢
    exact hflg h1
  · intro hmg
    have h1 : ts₁.memTaint = .pub := by
      rw [hmg] at hmem; cases h' : ts₁.memTaint <;> simp [Taint.leq, h'] at hmem ⊢
    exact hm h1

private theorem extUpdateTaint_eq (f : Gpr → Taint) (r : Gpr) (t : Taint) :
    updateTaint f r t r = t := by simp [updateTaint]

private theorem extUpdateTaint_ne (f : Gpr → Taint) {r g : Gpr} (t : Taint) (h : g ≠ r) :
    updateTaint f r t g = f g := by simp [updateTaint, beq_false_of_ne h]

private theorem stepExtInst_ct_preserve
    {bpc : Nat} {ins : ExtRewriteInst} {ts ts' : ExtCTTaintState} {s₁ s₂ : ExtRWState}
    (hct : stepExtCTTaint ins ts = some ts')
    (hpub : ExtPubAgree ts s₁ s₂) :
    (stepExtInst bpc ins s₁).2 = (stepExtInst bpc ins s₂).2 ∧
    ExtPubAgree ts' (stepExtInst bpc ins s₁).1 (stepExtInst bpc ins s₂).1 := by
  rcases hpub with ⟨hpc, hh, hf, hr, hv, hfl, hmem⟩
  cases ins with
  | nop =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    exact ⟨rfl, congrArg (· + 1) hpc, hh, hf, hr, hv, hfl, hmem⟩
  | movRR dst src =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hv, hfl, hmem⟩
    intro g hg
    by_cases hgd : g = dst
    · subst hgd; simp only [extUpdateTaint_eq] at hg; simp [stepExtInst, updateReg_eq, hr src hg]
    · simp only [extUpdateTaint_ne _ _ hgd] at hg; simp [stepExtInst, updateReg_ne _ _ hgd, hr g hg]
  | movZero dst =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hv, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgd : g = dst
    · subst hgd; simp [stepExtInst, updateReg_eq]
    · simp only [extUpdateTaint_ne _ _ hgd] at hg; simp [stepExtInst, updateReg_ne _ _ hgd, hr g hg]
  | movImm64 dst imm =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hv, hfl, hmem⟩
    intro g hg
    by_cases hgd : g = dst
    · subst hgd; simp [stepExtInst, updateReg_eq]
    · simp only [extUpdateTaint_ne _ _ hgd] at hg; simp [stepExtInst, updateReg_ne _ _ hgd, hr g hg]
  | addImm r imm | subImm r imm | andImm r imm | orImm r imm | xorImm r imm
  | shlImm8 r imm | shrImm8 r imm | rol64 r imm =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hv, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepExtInst, updateReg_eq, hr g hg]
    · simp [stepExtInst, updateReg_ne _ _ hgr, hr g hg]
  | bswap64 r =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hv, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepExtInst, updateReg_eq, hr g hg]
    · simp [stepExtInst, updateReg_ne _ _ hgr, hr g hg]
  | notR r =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hv, hfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepExtInst, updateReg_eq, hr g hg]
    · simp [stepExtInst, updateReg_ne _ _ hgr, hr g hg]
  | addRR dst src | subRR dst src | andRR dst src | orRR dst src | xorRR dst src =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hv, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgd : g = dst
    · subst hgd
      simp only [extUpdateTaint_eq, extTaint_join_pub_iff] at hg
      simp [stepExtInst, updateReg_eq, hr g hg.1, hr src hg.2]
    · simp only [extUpdateTaint_ne _ _ hgd] at hg
      simp [stepExtInst, updateReg_ne _ _ hgd, hr g hg]
  | vXorRR dst src | vAndRR dst src | vOrRR dst src =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, hr, ?_, hfl, hmem⟩
    intro v hvg
    by_cases hvd : v = dst
    · subst hvd
      simp only [updateVTaint_eq, extTaint_join_pub_iff] at hvg
      simp [stepExtInst, updateVReg_eq, hv v hvg.1, hv src hvg.2]
    · simp only [updateVTaint_ne _ _ hvd] at hvg
      simp [stepExtInst, updateVReg_ne _ _ hvd, hv v hvg]
  | vZero dst =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, hr, ?_, hfl, hmem⟩
    intro v hvg
    by_cases hvd : v = dst
    · subst hvd; simp [stepExtInst, updateVReg_eq]
    · simp only [updateVTaint_ne _ _ hvd] at hvg
      simp [stepExtInst, updateVReg_ne _ _ hvd, hv v hvg]
  | vRol32x4 r imm | vRol64x2 r imm =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, hr, ?_, hfl, hmem⟩
    intro v hvg
    by_cases hvr : v = r
    · subst hvr; simp [stepExtInst, updateVReg_eq, hv v hvg]
    · simp [stepExtInst, updateVReg_ne _ _ hvr, hv v hvg]
  | loadMem dst addrReg =>
    simp only [stepExtCTTaint] at hct
    cases ha : ts.regTaint addrReg with
    | sec => simp [ha] at hct
    | pub =>
      simp only [ha] at hct; injection hct with hts; subst hts
      have haddr : s₁.regs addrReg = s₂.regs addrReg := hr addrReg ha
      refine ⟨by simp [stepExtInst, haddr], congrArg (· + 1) hpc, hh, hf, ?_, hv, hfl, hmem⟩
      intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp only [extUpdateTaint_eq] at hg
        simp [stepExtInst, updateReg_eq, haddr, hmem hg]
      · simp only [extUpdateTaint_ne _ _ hgd] at hg
        simp [stepExtInst, updateReg_ne _ _ hgd, hr g hg]
  | storeMem addrReg valReg =>
    simp only [stepExtCTTaint] at hct
    cases ha : ts.regTaint addrReg with
    | sec => simp [ha] at hct
    | pub =>
      simp only [ha] at hct; injection hct with hts; subst hts
      have haddr : s₁.regs addrReg = s₂.regs addrReg := hr addrReg ha
      refine ⟨by simp [stepExtInst, haddr], congrArg (· + 1) hpc, hh, hf, hr, hv, hfl, ?_⟩
      intro hmp
      simp only [extTaint_join_pub_iff] at hmp
      simp [stepExtInst, haddr, hr valReg hmp.2, hmem hmp.1]
  | cmpRR lhs rhs =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, hr, hv, ?_, hmem⟩
    intro hfp
    simp only [extTaint_join_pub_iff] at hfp
    simp [stepExtInst, hr lhs hfp.1, hr rhs hfp.2]
  | condBranch cc tgt =>
    simp only [stepExtCTTaint] at hct
    cases hft : ts.flagsTaint with
    | sec => simp [hft] at hct
    | pub =>
      simp only [hft] at hct; injection hct with hts; subst hts
      have hflEq : s₁.flags = s₂.flags := hfl hft
      simp only [stepExtInst, hflEq]
      cases hfl2 : s₂.flags with
      | none => exact ⟨rfl, hpc, hh, rfl, hr, hv, fun _ => rfl, hmem⟩
      | some fl =>
        cases hev : evalCond cc fl with
        | false =>
          refine ⟨rfl, ?_⟩
          simp only [hev, Bool.false_eq_true, ↓reduceIte]
          exact ⟨congrArg (· + 1) hpc, hh, hf, hr, hv, fun _ => rfl, hmem⟩
        | true =>
          refine ⟨rfl, ?_⟩
          simp only [hev, ↓reduceIte]
          exact ⟨rfl, hh, hf, hr, hv, fun _ => rfl, hmem⟩
  | ret =>
    simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
    exact ⟨rfl, hpc, rfl, hf, hr, hv, hfl, hmem⟩

private theorem verifyExtCTTable_sound
    {prog : List ExtRewriteInst} {initTaint : ExtCTTaintState}
    {tbl : List (Option ExtCTTaintState)}
    (hver : verifyExtCTTable prog initTaint tbl = true) :
    ∀ (fuel : Nat) (s₁ s₂ : ExtRWState) (ts : ExtCTTaintState),
      tbl[s₁.pc]? = some (some ts) →
      ExtPubAgree ts s₁ s₂ →
      ∀ (sf₁ : ExtRWState) (tr₁ : List LeakEvent),
        execExt prog fuel s₁ = some (sf₁, tr₁) →
        ∃ sf₂, execExt prog fuel s₂ = some (sf₂, tr₁) := by
  unfold verifyExtCTTable at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨⟨⟨htblLen, _⟩, _⟩, hallPc⟩
  have hlenEq : tbl.length = prog.length := beq_iff_eq.mp htblLen
  intro fuel
  induction fuel with
  | zero =>
    intro s₁ s₂ ts _ hpub sf₁ tr₁ hex₁
    rcases hpub with ⟨_, hh, hf, _, _, _, _⟩
    simp only [execExt] at hex₁ ⊢
    rw [← hh, ← hf]
    cases h1 : s₁.halted <;> cases h2 : s₁.fault <;> simp [h1, h2] at hex₁ ⊢
    exact hex₁.2
  | succ fuel' ih =>
    intro s₁ s₂ ts htbl hpub sf₁ tr₁ hex₁
    rcases hpub with ⟨hpc, hh, hf, hr, hv, hfl, hmem⟩
    have hpubFull : ExtPubAgree ts s₁ s₂ := ⟨hpc, hh, hf, hr, hv, hfl, hmem⟩
    simp only [execExt] at hex₁ ⊢
    rw [← hf, ← hh]
    by_cases hflt : s₁.fault = true
    · simp [hflt] at hex₁
    by_cases hhl : s₁.halted = true
    · simp [hflt, hhl] at hex₁ ⊢; exact hex₁.2
    simp only [hflt, hhl, Bool.false_eq_true, ↓reduceIte] at hex₁ ⊢
    have hpcLt : s₁.pc < prog.length := by
      have : s₁.pc < tbl.length :=
        Nat.lt_of_not_le fun hge => by
          have hnone : tbl[s₁.pc]? = none := List.getElem?_eq_none hge
          rw [hnone] at htbl; cases htbl
      omega
    have hpcOk := List.all_eq_true.mp hallPc s₁.pc (List.mem_range.mpr hpcLt)
    simp only [htbl] at hpcOk
    cases hget : prog[s₁.pc]? with
    | none => simp only [hget] at hpcOk; cases hpcOk
    | some ins =>
      simp only [hget] at hpcOk
      cases hct : stepExtCTTaint ins ts with
      | none => simp only [hct] at hpcOk; cases hpcOk
      | some ts' =>
        simp only [hct] at hpcOk
        have hstep1 : stepExt prog s₁ = stepExtInst (extByteOffset prog s₁.pc) ins s₁ := by
          simp [stepExt, hhl, hflt, hget]
        have hstep2 : stepExt prog s₂ = stepExtInst (extByteOffset prog s₁.pc) ins s₂ := by
          simp [stepExt, ← hh, ← hf, hhl, hflt, ← hpc, hget]
        rw [hstep1] at hex₁; rw [hstep2]
        rcases stepExtInst_ct_preserve (bpc := extByteOffset prog s₁.pc) hct hpubFull with
          ⟨hevEq, hpub'⟩
        rw [← hevEq]
        cases hrec : execExt prog fuel' (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1 with
        | none => rw [hrec] at hex₁; cases hex₁
        | some p =>
          rw [hrec] at hex₁
          injection hex₁ with hp
          have hp2 : (stepExtInst (extByteOffset prog s₁.pc) ins s₁).2 ++ p.2 = tr₁ :=
            congrArg Prod.snd hp
          have hnext : ∃ tsNext,
              tbl[(stepExtInst (extByteOffset prog s₁.pc) ins s₁).1.pc]? = some (some tsNext) ∧
              ExtPubAgree tsNext
                (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1
                (stepExtInst (extByteOffset prog s₁.pc) ins s₂).1 := by
            cases ins with
            | ret =>
              simp only [stepExtCTTaint] at hct; injection hct with hts; subst hts
              exact ⟨ts, by simpa [stepExtInst] using htbl, hpub'⟩
            | condBranch cc tgt =>
              have hts : ts' = ts := by
                cases hft : ts.flagsTaint <;> simp [stepExtCTTaint, hft] at hct
                exact hct.symm
              simp only [Bool.and_eq_true] at hpcOk
              simp only [stepExtInst] at hpub' ⊢
              cases hfl1 : s₁.flags with
              | none =>
                exact ⟨ts, by simpa [hfl1] using htbl, by subst hts; simpa [hfl1] using hpub'⟩
              | some fl =>
                cases hev : evalCond cc fl with
                | false =>
                  have hEdge := hpcOk.2; unfold checkExtCTEdge at hEdge
                  cases hdst : tbl[s₁.pc + 1]? with
                  | none => rw [hdst] at hEdge; cases hEdge
                  | some o =>
                    cases o with
                    | none => rw [hdst] at hEdge; cases hEdge
                    | some tsNext =>
                      rw [hdst] at hEdge
                      exact ⟨tsNext, by simpa [hfl1, hev] using hdst,
                        by simpa [hfl1] using extPubAgree_mono hEdge hpub'⟩
                | true =>
                  have hEdge := hpcOk.1; unfold checkExtCTEdge at hEdge
                  cases hdst : tbl[tgt]? with
                  | none => rw [hdst] at hEdge; cases hEdge
                  | some o =>
                    cases o with
                    | none => rw [hdst] at hEdge; cases hEdge
                    | some tsNext =>
                      rw [hdst] at hEdge
                      exact ⟨tsNext, by simpa [hfl1, hev] using hdst,
                        by simpa [hfl1] using extPubAgree_mono hEdge hpub'⟩
            | _ =>
              unfold checkExtCTEdge at hpcOk
              cases hdst : tbl[s₁.pc + 1]? with
              | none => rw [hdst] at hpcOk; cases hpcOk
              | some o =>
                cases o with
                | none => rw [hdst] at hpcOk; cases hpcOk
                | some tsNext =>
                  rw [hdst] at hpcOk
                  exact ⟨tsNext, by simpa [stepExtInst] using hdst, extPubAgree_mono hpcOk hpub'⟩
          rcases hnext with ⟨tsNext, htblNext, hpubNext⟩
          obtain ⟨sf₂, hex₂⟩ := ih
            (stepExtInst (extByteOffset prog s₁.pc) ins s₁).1
            (stepExtInst (extByteOffset prog s₁.pc) ins s₂).1
            tsNext htblNext hpubNext p.1 p.2 hrec
          rw [hex₂]
          exact ⟨sf₂, by dsimp only; rw [hp2]⟩

/-- **Separate Constant-Time Gate Soundness (`checkExtProgramCT_sound`)**:
    Any program passing `checkExtProgramCT` emits identical `LeakEvent` traces on all pairs
    of initial states agreeing on public inputs. -/
theorem checkExtProgramCT_sound (prog : List ExtRewriteInst) (initTaint : ExtCTTaintState)
    (hct : checkExtProgramCT prog initTaint = true) :
    ∀ (fuel : Nat) (regs₁ regs₂ : RegFile) (vregs₁ vregs₂ : VRegFile) (mem₁ mem₂ : Mem)
      (sf₁ sf₂ : ExtRWState) (tr₁ tr₂ : List LeakEvent),
      ExtPubAgree initTaint (mkInitExtState regs₁ vregs₁ mem₁) (mkInitExtState regs₂ vregs₂ mem₂) →
      execExt prog fuel (mkInitExtState regs₁ vregs₁ mem₁) = some (sf₁, tr₁) →
      execExt prog fuel (mkInitExtState regs₂ vregs₂ mem₂) = some (sf₂, tr₂) →
      tr₁ = tr₂ := by
  intro fuel regs₁ regs₂ vregs₁ vregs₂ mem₁ mem₂ sf₁ sf₂ tr₁ tr₂ hpub hex₁ hex₂
  unfold checkExtProgramCT at hct
  have hEntry : checkExtCTEdge (computeExtCTTable prog initTaint) 0 initTaint = true := by
    unfold verifyExtCTTable at hct
    simp only [Bool.and_eq_true] at hct
    exact hct.1.2
  unfold checkExtCTEdge at hEntry
  cases h0 : (computeExtCTTable prog initTaint)[0]? with
  | none => rw [h0] at hEntry; cases hEntry
  | some o =>
    cases o with
    | none => rw [h0] at hEntry; cases hEntry
    | some ts0 =>
      rw [h0] at hEntry
      have hpub0 := extPubAgree_mono hEntry hpub
      obtain ⟨sf₂', hex₂'⟩ := verifyExtCTTable_sound hct fuel
        (mkInitExtState regs₁ vregs₁ mem₁) (mkInitExtState regs₂ vregs₂ mem₂) ts0 h0 hpub0 sf₁ tr₁ hex₁
      rw [hex₂'] at hex₂
      injection hex₂ with hp
      exact congrArg Prod.snd hp

/-! ============================================================================
    SECTION 5: Positive Multi-Rule Scalar+SIMD Instance & 3 Fail-Closed Negative Controls
    ============================================================================ -/

def extDemoInitTaint : ExtCTTaintState :=
  { regTaint   := fun g => if g == .rdi || g == .rsi then .sec else .pub
    vregTaint  := fun v => if v == .v0 then .sec else .pub
    flagsTaint := .pub
    memTaint   := .pub }

/-- Concrete 19-instruction / 104-byte program exercising scalar identity, zero-idiom,
    shift/rotate/constant fusion, double-NOT cancellation, and packed 4×32-bit / 2×64-bit
    SIMD rules simultaneously! -/
def extDemoOrigProg : List ExtRewriteInst :=
  [ .nop,                         -- Rule 101: -1 B
    .addImm .rdi 0#32,            -- Rule 102: -7 B
    .xorRR .r8 .r8,               -- Rule 108: -> movZero .r8 (3 B)
    .andRR .rdi .rdi,             -- Rule 110: -3 B
    .shlImm8 .rdi 3,              -- Rule 114: fuse with next -> shlImm8 .rdi 7 (-4 B)
    .shlImm8 .rdi 4,
    .rol64 .rdi 11,               -- Rule 116: fuse with next -> rol64 .rdi 24 (-4 B)
    .rol64 .rdi 13,
    .notR .rdi,                   -- Rule 117: cancel (-6 B)
    .notR .rdi,
    .addImm .rdi 5#32,            -- Rule 118: fuse -> addImm .rdi 12 (-7 B)
    .addImm .rdi 7#32,
    .xorImm .rdi 0xAA#32,         -- Rule 119: fuse -> xorImm .rdi 0xFF (-7 B)
    .xorImm .rdi 0x55#32,
    .vXorRR .v1 .v1,              -- Rule 120: -> vZero .v1 (-1 B)
    .vRol32x4 .v0 16,             -- Rule 121: fuse -> vRol32x4 .v0 28 (-7 B)
    .vRol32x4 .v0 12,
    .vAndRR .v0 .v0,              -- Rule 123: -4 B
    .movRR .rax .rdi,
    .ret ]

def extDemoTrace : RewriteTrace :=
  [ { offset := 0, ruleId := 101 },
    { offset := 0, ruleId := 102 },
    { offset := 0, ruleId := 108 },
    { offset := 1, ruleId := 110 },
    { offset := 1, ruleId := 114 },
    { offset := 2, ruleId := 116 },
    { offset := 3, ruleId := 117 },
    { offset := 3, ruleId := 118 },
    { offset := 4, ruleId := 119 },
    { offset := 5, ruleId := 120 },
    { offset := 6, ruleId := 121 },
    { offset := 7, ruleId := 123 } ]

def extDemoOptProg : List ExtRewriteInst :=
  applyExtRewriteTrace extDemoOrigProg extDemoTrace

theorem extDemoTrace_valid : checkExtRewriteTrace extDemoOrigProg extDemoTrace = true := rfl

theorem extDemoOpt_ct_valid : checkExtProgramCT extDemoOptProg extDemoInitTaint = true := rfl

theorem extDemo_exact_shrinkage :
    extDemoOrigProg.length = 20 ∧ extDemoOptProg.length = 9 ∧
    extBytesLen extDemoOrigProg = 90 ∧ extBytesLen extDemoOptProg = 39 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Verified 7-byte EVEX `VPROLD`/`VPROLQ` byte encoding parity with `llvm-mc 21.1.8`. -/
theorem encodeExtInst_evex_vprol_kat :
    encodeExtInst (.vRol32x4 .v0 16) = [0x62, 0xf1, 0x7d, 0x08, 0x72, 0xc8, 0x10] ∧
    encodeExtInst (.vRol32x4 .v1 12) = [0x62, 0xf1, 0x75, 0x08, 0x72, 0xc9, 0x0c] ∧
    encodeExtInst (.vRol64x2 .v2 7)  = [0x62, 0xf1, 0xed, 0x08, 0x72, 0xca, 0x07] ∧
    encodeExtInst (.vRol64x2 .v3 31) = [0x62, 0xf1, 0xe5, 0x08, 0x72, 0xcb, 0x1f] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem positive_ext_rewrite_and_ct_sound :
    extDemoOptProg.length < extDemoOrigProg.length ∧
    extBytesLen extDemoOptProg < extBytesLen extDemoOrigProg ∧
    (∀ (fuel : Nat) (regs0 : RegFile) (vregs0 : VRegFile) (mem0 : Mem)
      (sf₁ : ExtRWState) (evs₁ : List LeakEvent),
      execExt extDemoOrigProg fuel (mkInitExtState regs0 vregs0 mem0) = some (sf₁, evs₁) →
      ∃ (sf₂ : ExtRWState) (evs₂ : List LeakEvent),
        execExt extDemoOptProg fuel (mkInitExtState regs0 vregs0 mem0) = some (sf₂, evs₂) ∧
        ExtFunctionalEquiv sf₁ sf₂) ∧
    (∀ (fuel : Nat) (regs₁ regs₂ : RegFile) (vregs₁ vregs₂ : VRegFile) (mem₁ mem₂ : Mem)
      (sf₁ sf₂ : ExtRWState) (tr₁ tr₂ : List LeakEvent),
      ExtPubAgree extDemoInitTaint (mkInitExtState regs₁ vregs₁ mem₁) (mkInitExtState regs₂ vregs₂ mem₂) →
      execExt extDemoOptProg fuel (mkInitExtState regs₁ vregs₁ mem₁) = some (sf₁, tr₁) →
      execExt extDemoOptProg fuel (mkInitExtState regs₂ vregs₂ mem₂) = some (sf₂, tr₂) →
      tr₁ = tr₂) := by
  have hrep := replayExtRewriteTrace_sound extDemoOrigProg extDemoTrace extDemoTrace_valid
  have hct  := checkExtProgramCT_sound extDemoOptProg extDemoInitTaint extDemoOpt_ct_valid
  exact ⟨by decide, by decide, hrep.2.2, hct⟩

/-- Negative Control 1: Hostile functionally equivalent secret-dependent branch rewrite. -/
def badExtSecretBranchProg : List ExtRewriteInst :=
  [ .movRR .rax .rsi,
    .cmpRR .rdi .rsi,
    .condBranch .eq 4,
    .movRR .rax .rdi,
    .ret ]

/-- Negative Control 2: Hostile functionally equivalent secret-dependent load address rewrite. -/
def badExtSecretLoadAddrProg : List ExtRewriteInst :=
  [ .loadMem .r8 .rdi,
    .movRR .rax .rdi,
    .ret ]

/-- Negative Control 3: Hostile secret-dependent store address rewrite (even writing public 0). -/
def badExtSecretStoreAddrProg : List ExtRewriteInst :=
  [ .movZero .r8,
    .storeMem .rdi .r8,
    .movRR .rax .rdi,
    .ret ]

private def zeroVRegs : VRegFile := fun _ => v128Zero

theorem neg_ext_secret_branch_rejected :
    checkExtProgramCT badExtSecretBranchProg extDemoInitTaint = false ∧
    ∃ (regs₁ regs₂ : RegFile) (mem0 : Mem) (sf₁ sf₂ : ExtRWState) (tr₁ tr₂ : List LeakEvent),
      ExtPubAgree extDemoInitTaint
        (mkInitExtState regs₁ zeroVRegs mem0) (mkInitExtState regs₂ zeroVRegs mem0) ∧
      execExt badExtSecretBranchProg 8 (mkInitExtState regs₁ zeroVRegs mem0) = some (sf₁, tr₁) ∧
      execExt badExtSecretBranchProg 8 (mkInitExtState regs₂ zeroVRegs mem0) = some (sf₂, tr₂) ∧
      tr₁ ≠ tr₂ := by
  refine ⟨rfl, ?_⟩
  let regs₁ : RegFile := fun _ => 0#64
  let regs₂ : RegFile := fun g => if g == .rdi then 1#64 else 0#64
  let mem0  : Mem     := fun _ => 0
  refine ⟨regs₁, regs₂, mem0, _, _, _, _, ?_, rfl, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro g hg
    cases g <;> simp [mkInitExtState, extDemoInitTaint, regs₁, regs₂] at hg ⊢
  · decide

theorem neg_ext_secret_load_addr_rejected :
    checkExtProgramCT badExtSecretLoadAddrProg extDemoInitTaint = false ∧
    ∃ (regs₁ regs₂ : RegFile) (mem0 : Mem) (sf₁ sf₂ : ExtRWState) (tr₁ tr₂ : List LeakEvent),
      ExtPubAgree extDemoInitTaint
        (mkInitExtState regs₁ zeroVRegs mem0) (mkInitExtState regs₂ zeroVRegs mem0) ∧
      execExt badExtSecretLoadAddrProg 8 (mkInitExtState regs₁ zeroVRegs mem0) = some (sf₁, tr₁) ∧
      execExt badExtSecretLoadAddrProg 8 (mkInitExtState regs₂ zeroVRegs mem0) = some (sf₂, tr₂) ∧
      tr₁ ≠ tr₂ := by
  refine ⟨rfl, ?_⟩
  let regs₁ : RegFile := fun g => if g == .rdi then 0x1000#64 else 0#64
  let regs₂ : RegFile := fun g => if g == .rdi then 0x2000#64 else 0#64
  let mem0  : Mem     := fun _ => 0
  refine ⟨regs₁, regs₂, mem0, _, _, _, _, ?_, rfl, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro g hg
    cases g <;> simp [mkInitExtState, extDemoInitTaint, regs₁, regs₂] at hg ⊢
  · decide

theorem neg_ext_secret_store_addr_rejected :
    checkExtProgramCT badExtSecretStoreAddrProg extDemoInitTaint = false ∧
    ∃ (regs₁ regs₂ : RegFile) (mem0 : Mem) (sf₁ sf₂ : ExtRWState) (tr₁ tr₂ : List LeakEvent),
      ExtPubAgree extDemoInitTaint
        (mkInitExtState regs₁ zeroVRegs mem0) (mkInitExtState regs₂ zeroVRegs mem0) ∧
      execExt badExtSecretStoreAddrProg 8 (mkInitExtState regs₁ zeroVRegs mem0) = some (sf₁, tr₁) ∧
      execExt badExtSecretStoreAddrProg 8 (mkInitExtState regs₂ zeroVRegs mem0) = some (sf₂, tr₂) ∧
      tr₁ ≠ tr₂ := by
  refine ⟨rfl, ?_⟩
  let regs₁ : RegFile := fun g => if g == .rdi then 0x3000#64 else 0#64
  let regs₂ : RegFile := fun g => if g == .rdi then 0x4000#64 else 0#64
  let mem0  : Mem     := fun _ => 0
  refine ⟨regs₁, regs₂, mem0, _, _, _, _, ?_, rfl, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro g hg
    cases g <;> simp [mkInitExtState, extDemoInitTaint, regs₁, regs₂] at hg ⊢
  · decide

/-- Negative Control 4: Signed 32-bit overflow in `addImm` fusion (`0x7FFFFFFF + 1`) is
    rejected fail-closed because `sext64(0x7FFFFFFF) + sext64(1) ≠ sext64(0x80000000)`. -/
def badExtAddImmOverflowProg : List ExtRewriteInst :=
  [ .addImm .rdi 0x7FFFFFFF#32,
    .addImm .rdi 1#32,
    .movRR .rax .rdi,
    .ret ]

theorem neg_ext_addImm_overflow_rejected :
    checkExtStepValid badExtAddImmOverflowProg { offset := 0, ruleId := 118 } = false ∧
    BitVec.signExtend 64 (0x7FFFFFFF#32) + BitVec.signExtend 64 (1#32) ≠
      BitVec.signExtend 64 (0x7FFFFFFF#32 + 1#32) :=
  ⟨rfl, by decide⟩

/-! ============================================================================
    SECTION 6: Named Theorem Exports for Rules 1–3 & 101–124 (Rust↔Lean Parity)
    ============================================================================ -/

/-- Explicit soundness proposition of a `NobleRewriteTrace.RewriteRule` window. -/
def BaseRuleSoundProp (rule : NobleRewriteTrace.RewriteRule) : Prop :=
  ∀ (s₁ s₂ : NobleRewriteTrace.RWState),
    s₁.halted = false → s₁.fault = false →
    s₂.halted = false → s₂.fault = false →
    s₁.mem = s₂.mem →
    NobleRewriteTrace.agreeExcept rule.sideCond.scratchDead s₁.regs s₂.regs →
    (rule.sideCond.flagsDeadAfterWindow = false → s₁.flags = s₂.flags) →
    let s₁' := NobleRewriteTrace.execWindow rule.pattern s₁
    let s₂' := NobleRewriteTrace.execWindow rule.replacement s₂
    s₁'.halted = false ∧ s₁'.fault = false ∧
    s₂'.halted = false ∧ s₂'.fault = false ∧
    s₁'.mem = s₂'.mem ∧
    NobleRewriteTrace.agreeExcept rule.sideCond.scratchDead s₁'.regs s₂'.regs ∧
    (rule.sideCond.flagsDeadAfterWindow = false → s₁'.flags = s₂'.flags)

/-- Explicit soundness proposition of an `ExtRewriteRule` window. -/
def ExtRuleSoundProp (rule : ExtRewriteRule) : Prop :=
  ∀ (s₁ s₂ : ExtRWState),
    s₁.halted = false → s₁.fault = false →
    s₂.halted = false → s₂.fault = false →
    s₁.regs = s₂.regs →
    s₁.vregs = s₂.vregs →
    s₁.mem = s₂.mem →
    (rule.flagsDeadAfter = false → s₁.flags = s₂.flags) →
    let s₁' := execExtWindow rule.pattern s₁
    let s₂' := execExtWindow rule.replacement s₂
    s₁'.halted = false ∧ s₁'.fault = false ∧
    s₂'.halted = false ∧ s₂'.fault = false ∧
    s₁'.regs = s₂'.regs ∧
    s₁'.vregs = s₂'.vregs ∧
    s₁'.mem = s₂'.mem ∧
    (rule.flagsDeadAfter = false → s₁'.flags = s₂'.flags)

theorem rule1_compact_shift_one_sound (r : Gpr) :
    BaseRuleSoundProp (NobleRewriteTrace.rule1_compact_shift_one r) :=
  (NobleRewriteTrace.rule1_compact_shift_one r).sound

theorem rule2_dead_self_mov_elim_sound (r : Gpr) :
    BaseRuleSoundProp (NobleRewriteTrace.rule2_dead_self_mov_elim r) :=
  (NobleRewriteTrace.rule2_dead_self_mov_elim r).sound

theorem rule3_double_bswap64_cancel_sound (r : Gpr) :
    BaseRuleSoundProp (NobleRewriteTrace.rule3_double_bswap64_cancel r) :=
  (NobleRewriteTrace.rule3_double_bswap64_cancel r).sound

theorem rule101_nop_elim_sound : ExtRuleSoundProp rule101_nop_elim :=
  rule101_nop_elim.sound
theorem rule102_add_zero_elim_sound (r : Gpr) : ExtRuleSoundProp (rule102_add_zero_elim r) :=
  (rule102_add_zero_elim r).sound
theorem rule103_sub_zero_elim_sound (r : Gpr) : ExtRuleSoundProp (rule103_sub_zero_elim r) :=
  (rule103_sub_zero_elim r).sound
theorem rule104_or_zero_elim_sound (r : Gpr) : ExtRuleSoundProp (rule104_or_zero_elim r) :=
  (rule104_or_zero_elim r).sound
theorem rule105_xor_zero_elim_sound (r : Gpr) : ExtRuleSoundProp (rule105_xor_zero_elim r) :=
  (rule105_xor_zero_elim r).sound
theorem rule106_shl_zero_elim_sound (r : Gpr) : ExtRuleSoundProp (rule106_shl_zero_elim r) :=
  (rule106_shl_zero_elim r).sound
theorem rule107_shr_zero_elim_sound (r : Gpr) : ExtRuleSoundProp (rule107_shr_zero_elim r) :=
  (rule107_shr_zero_elim r).sound
theorem rule108_xor_self_zero_sound (r : Gpr) : ExtRuleSoundProp (rule108_xor_self_zero r) :=
  (rule108_xor_self_zero r).sound
theorem rule109_sub_self_zero_sound (r : Gpr) : ExtRuleSoundProp (rule109_sub_self_zero r) :=
  (rule109_sub_self_zero r).sound
theorem rule110_and_self_elim_sound (r : Gpr) : ExtRuleSoundProp (rule110_and_self_elim r) :=
  (rule110_and_self_elim r).sound
theorem rule111_or_self_elim_sound (r : Gpr) : ExtRuleSoundProp (rule111_or_self_elim r) :=
  (rule111_or_self_elim r).sound
theorem rule112_and_zero_elim_sound (r : Gpr) : ExtRuleSoundProp (rule112_and_zero_elim r) :=
  (rule112_and_zero_elim r).sound
theorem rule113_mov_imm_zero_canon_sound (r : Gpr) : ExtRuleSoundProp (rule113_mov_imm_zero_canon r) :=
  (rule113_mov_imm_zero_canon r).sound
theorem rule114_shl_fuse_sound (r : Gpr) (c1 c2 : UInt8) (h : c1.toNat + c2.toNat < 64) :
    ExtRuleSoundProp (rule114_shl_fuse r c1 c2 h) :=
  (rule114_shl_fuse r c1 c2 h).sound
theorem rule115_shr_fuse_sound (r : Gpr) (c1 c2 : UInt8) (h : c1.toNat + c2.toNat < 64) :
    ExtRuleSoundProp (rule115_shr_fuse r c1 c2 h) :=
  (rule115_shr_fuse r c1 c2 h).sound
theorem rule116_rol64_fuse_sound (r : Gpr) (c1 c2 : UInt8) :
    ExtRuleSoundProp (rule116_rol64_fuse r c1 c2) :=
  (rule116_rol64_fuse r c1 c2).sound
theorem rule117_double_not_cancel_sound (r : Gpr) : ExtRuleSoundProp (rule117_double_not_cancel r) :=
  (rule117_double_not_cancel r).sound
theorem rule118_add_imm_fuse_sound (r : Gpr) (c1 c2 : BitVec 32)
    (h : addImm32NoOverflow c1 c2 = true) : ExtRuleSoundProp (rule118_add_imm_fuse r c1 c2 h) :=
  (rule118_add_imm_fuse r c1 c2 h).sound
theorem rule119_xor_imm_fuse_sound (r : Gpr) (c1 c2 : BitVec 32) :
    ExtRuleSoundProp (rule119_xor_imm_fuse r c1 c2) :=
  (rule119_xor_imm_fuse r c1 c2).sound
theorem rule120_v_xor_self_zero_sound (v : VReg) : ExtRuleSoundProp (rule120_v_xor_self_zero v) :=
  (rule120_v_xor_self_zero v).sound
theorem rule121_v_rol32x4_fuse_sound (v : VReg) (c1 c2 : UInt8) :
    ExtRuleSoundProp (rule121_v_rol32x4_fuse v c1 c2) :=
  (rule121_v_rol32x4_fuse v c1 c2).sound
theorem rule122_v_rol64x2_fuse_sound (v : VReg) (c1 c2 : UInt8) :
    ExtRuleSoundProp (rule122_v_rol64x2_fuse v c1 c2) :=
  (rule122_v_rol64x2_fuse v c1 c2).sound
theorem rule123_v_and_self_elim_sound (v : VReg) : ExtRuleSoundProp (rule123_v_and_self_elim v) :=
  (rule123_v_and_self_elim v).sound
theorem rule124_v_or_self_elim_sound (v : VReg) : ExtRuleSoundProp (rule124_v_or_self_elim v) :=
  (rule124_v_or_self_elim v).sound

/-! ============================================================================
    SECTION 7: Wave 52 Corpus-Firing x86-64 Rewrite Rules (IDs 201–212) + Controls
    ============================================================================ -/

/-- Exact 64-bit memory overwrite law: two consecutive `writeMem64Le` writes to the same
    address leave only the second value in memory. -/
theorem writeMem64Le_overwrite_same (m : Mem) (addr v1 v2 : W) :
    writeMem64Le (writeMem64Le m addr v1) addr v2 = writeMem64Le m addr v2 := by
  funext a
  unfold writeMem64Le
  by_cases h0 : a == addr
  · simp [h0]
  by_cases h1 : a == addr + 1#64
  · simp [h0, h1]
  by_cases h2 : a == addr + 2#64
  · simp [h0, h1, h2]
  by_cases h3 : a == addr + 3#64
  · simp [h0, h1, h2, h3]
  by_cases h4 : a == addr + 4#64
  · simp [h0, h1, h2, h3, h4]
  by_cases h5 : a == addr + 5#64
  · simp [h0, h1, h2, h3, h4, h5]
  by_cases h6 : a == addr + 6#64
  · simp [h0, h1, h2, h3, h4, h5, h6]
  by_cases h7 : a == addr + 7#64
  · simp [h0, h1, h2, h3, h4, h5, h6, h7]
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Exact Intel SDM Vol. 2 flags computed by 64-bit `ALU` instructions (`add/sub/and/or/xor`). -/
def w52FlagsOfAlu64 (op : AluOp) (a b : W) : X86Flags :=
  match op with
  | .add =>
    let res := a + b
    { zf  := (res == 0#64)
      cf  := decide (2 ^ 64 ≤ a.toNat + b.toNat)
      sf  := res.msb
      of_ := (a.msb == b.msb) && (res.msb != a.msb) }
  | .sub => flagsOfSub a b
  | .band | .bor | .bxor => flagsOfTest (evalAluOp op a b)

/-- Architectural x86-64 state for Wave 52 corpus peephole & spill-slot rewrite proofs. -/
structure W52X86State where
  pc    : Nat
  regs  : RegFile
  mem   : Mem
  flags : X86Flags

/-- Signed 8-bit PC-relative branch target helper (`jcc rel8` / `jmp rel8`). -/
def w52ApplyRel8 (nextPc : Nat) (rel8 : BitVec 8) : Option Nat :=
  let disp := rel8.toInt
  let tgt := (nextPc : Int) + disp
  if 0 ≤ tgt then some tgt.toNat else none

/-- Wave 52 x86-64 instruction subset covering spill-slot `[rbp - off]`, moves, immediates,
    ALU, `test`, `imul`, shifts, and near/short branches. -/
inductive W52X86Inst where
  | movRR      (dst src : Gpr)
  | movImm64   (dst : Gpr) (imm : W)
  | movImm32Z  (dst : Gpr) (imm : BitVec 32)
  | movImm32S  (dst : Gpr) (imm : BitVec 32)
  | aluRR      (op : AluOp) (dst src : Gpr)
  | aluRI8     (op : AluOp) (dst : Gpr) (imm : BitVec 8)
  | aluRI32    (op : AluOp) (dst : Gpr) (imm : BitVec 32)
  | imulRR     (dst src : Gpr)
  | shlImm8    (dst : Gpr) (shamt : UInt8)
  | testSelf   (r : Gpr)
  | loadSpill  (dst : Gpr) (off : W)
  | storeSpill (off : W) (src : Gpr)
  | jccRel32   (cc : CondCode) (rel32 : BitVec 32)
  | jccRel8    (cc : CondCode) (rel8 : BitVec 8)
  | jmpRel32   (rel32 : BitVec 32)
  | jmpRel8    (rel8 : BitVec 8)
  deriving DecidableEq, Repr

/-- Exact encoded byte length of each `W52X86Inst` (for monotonic size-reduction proofs). -/
def w52X86ByteLen : W52X86Inst → Nat
  | .movRR _ _      => 3
  | .movImm64 _ _   => 10
  | .movImm32Z d _  => if d.isExt then 6 else 5
  | .movImm32S _ _  => 7
  | .aluRR _ _ _    => 3
  | .aluRI8 _ _ _   => 4
  | .aluRI32 _ _ _  => 7
  | .imulRR _ _     => 4
  | .shlImm8 _ _    => 4
  | .testSelf _     => 3
  | .loadSpill _ _  => 4
  | .storeSpill _ _ => 4
  | .jccRel32 _ _   => 6
  | .jccRel8 _ _    => 2
  | .jmpRel32 _     => 5
  | .jmpRel8 _      => 2

/-- Pure architectural single-step semantics for `W52X86Inst`. -/
def w52X86Step (ins : W52X86Inst) (s : W52X86State) : W52X86State :=
  let nextPc := s.pc + w52X86ByteLen ins
  match ins with
  | .movRR dst src =>
    { s with pc := nextPc, regs := updateReg s.regs dst (s.regs src) }
  | .movImm64 dst imm =>
    { s with pc := nextPc, regs := updateReg s.regs dst imm }
  | .movImm32Z dst imm =>
    { s with pc := nextPc, regs := updateReg s.regs dst (BitVec.zeroExtend 64 imm) }
  | .movImm32S dst imm =>
    { s with pc := nextPc, regs := updateReg s.regs dst (BitVec.signExtend 64 imm) }
  | .aluRR op dst src =>
    let a := s.regs dst
    let b := s.regs src
    { s with pc := nextPc, regs := updateReg s.regs dst (evalAluOp op a b),
             flags := w52FlagsOfAlu64 op a b }
  | .aluRI8 op dst imm =>
    let a := s.regs dst
    let b := BitVec.signExtend 64 imm
    { s with pc := nextPc, regs := updateReg s.regs dst (evalAluOp op a b),
             flags := w52FlagsOfAlu64 op a b }
  | .aluRI32 op dst imm =>
    let a := s.regs dst
    let b := BitVec.signExtend 64 imm
    { s with pc := nextPc, regs := updateReg s.regs dst (evalAluOp op a b),
             flags := w52FlagsOfAlu64 op a b }
  | .imulRR dst src =>
    { s with pc := nextPc, regs := updateReg s.regs dst (s.regs dst * s.regs src) }
  | .shlImm8 dst shamt =>
    { s with pc := nextPc, regs := updateReg s.regs dst (s.regs dst <<< (shamt.toNat % 64)) }
  | .testSelf r =>
    { s with pc := nextPc, flags := flagsOfTest (s.regs r) }
  | .loadSpill dst off =>
    let addr := s.regs .rbp - off
    { s with pc := nextPc, regs := updateReg s.regs dst (readMem64Le s.mem addr) }
  | .storeSpill off src =>
    let addr := s.regs .rbp - off
    { s with pc := nextPc, mem := writeMem64Le s.mem addr (s.regs src) }
  | .jccRel32 cc rel32 =>
    if evalCond cc s.flags then
      { s with pc := (applyRel32 nextPc rel32).getD nextPc }
    else { s with pc := nextPc }
  | .jccRel8 cc rel8 =>
    if evalCond cc s.flags then
      { s with pc := (w52ApplyRel8 nextPc rel8).getD nextPc }
    else { s with pc := nextPc }
  | .jmpRel32 rel32 =>
    { s with pc := (applyRel32 nextPc rel32).getD nextPc }
  | .jmpRel8 rel8 =>
    { s with pc := (w52ApplyRel8 nextPc rel8).getD nextPc }

def w52X86Exec : List W52X86Inst → W52X86State → W52X86State
  | [], s => s
  | ins :: rest, s => w52X86Exec rest (w52X86Step ins s)

private theorem bv64_zext32_of_lt (imm : W) (hlt : imm.toNat < 2 ^ 32) :
    BitVec.zeroExtend 64 (imm.setWidth 32) = imm := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have h1 : imm.toNat % 2 ^ 32 = imm.toNat := Nat.mod_eq_of_lt hlt
  have h2 : imm.toNat < 2 ^ 64 := imm.isLt
  rw [h1, Nat.mod_eq_of_lt h2]

private theorem bv_getLsbD_ge {n : Nat} (x : BitVec n) (i : Nat) (h : n ≤ i) :
    x.getLsbD i = false := by
  rw [← BitVec.testBit_toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem bv64_sext32_eq_zext32_of_nonneg (imm : BitVec 32) (hpos : imm.msb = false) :
    BitVec.signExtend 64 imm = BitVec.zeroExtend 64 imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hge : imm.getLsbD i = false := bv_getLsbD_ge imm i (by omega)
    simp [h32, hpos, hge]

private theorem bv64_sext_sext8_32 (imm8 : BitVec 8) :
    BitVec.signExtend 64 (BitVec.signExtend 32 imm8) = BitVec.signExtend 64 imm8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp only [h32, ↓reduceIte, decide_true, Bool.true_and]
  · simp only [h32, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have hlt8 : ¬ (i < 8) := by omega
    have hlt31 : ¬ (31 < 8) := by omega
    simp [hlt8, hlt31]

private theorem bv64_mul_pow2 (v : W) (k : Nat) (hk : k < 64) :
    v * (1#64 <<< k) = v <<< k := by
  apply BitVec.eq_of_toNat_eq
  have hpow : (1#64 <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1 : (1#64 : W).toNat = 1 := rfl
    rw [h1, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)
  rw [BitVec.toNat_mul, hpow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem bv64_add_sub_assoc (x a b : W) : (x + a) - b = x + (a - b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv64_sub_eq_zero_iff (a b : W) : (a - b == 0#64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := by
      intro hz
      have h1 : a - b + b = 0#64 + b := congrArg (· + b) hz
      simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h h1
    simp [beq_false_of_ne h, beq_false_of_ne hne]

/-- **Rule 201 (`X86StoreReloadSameElim`)**:
    `[storeSpill off src, loadSpill src off]` (`src ≠ .rbp`) ≡ `[storeSpill off src]`
    on exact `(regs, mem, flags)`, shrinking encoded size by 4 bytes (`4 < 8`). -/
theorem rule201_x86_store_reload_same_elim (s : W52X86State) (off : W) (src : Gpr) :
    let sOrig := w52X86Exec [.storeSpill off src, .loadSpill src off] s
    let sOpt  := w52X86Exec [.storeSpill off src] s
    sOrig.regs = sOpt.regs ∧ sOrig.mem = sOpt.mem ∧ sOrig.flags = sOpt.flags ∧
    w52X86ByteLen (.storeSpill off src) <
      w52X86ByteLen (.storeSpill off src) + w52X86ByteLen (.loadSpill src off) := by
  refine ⟨?_, rfl, rfl, by simp [w52X86ByteLen]⟩
  simp only [w52X86Exec, w52X86Step, readMem64Le_writeMem64Le_eq, updateReg_self]

/-- **Rule 202 (`X86StoreReloadForwardMov`)**:
    `[storeSpill off src, loadSpill dst off]` ≡ `[storeSpill off src, movRR dst src]`
    on exact `(regs, mem, flags)`, shrinking encoded size (`7 < 8`). -/
theorem rule202_x86_store_reload_forward_mov (s : W52X86State) (off : W) (dst src : Gpr) :
    let sOrig := w52X86Exec [.storeSpill off src, .loadSpill dst off] s
    let sOpt  := w52X86Exec [.storeSpill off src, .movRR dst src] s
    sOrig.regs = sOpt.regs ∧ sOrig.mem = sOpt.mem ∧ sOrig.flags = sOpt.flags ∧
    w52X86ByteLen (.storeSpill off src) + w52X86ByteLen (.movRR dst src) <
      w52X86ByteLen (.storeSpill off src) + w52X86ByteLen (.loadSpill dst off) := by
  refine ⟨?_, rfl, rfl, by simp [w52X86ByteLen]⟩
  simp only [w52X86Exec, w52X86Step, readMem64Le_writeMem64Le_eq]

/-- **Rule 203 (`X86MovPingPongElim`)**:
    Both ping-pong `[movRR a b, movRR b a]` and duplicate `[movRR a b, movRR a b]`
    reduce to `[movRR a b]` on exact `(regs, mem, flags)`, saving 3 bytes. -/
theorem rule203_x86_mov_ping_pong_elim (s : W52X86State) (a b : Gpr) :
    let sPing := w52X86Exec [.movRR a b, .movRR b a] s
    let sDup  := w52X86Exec [.movRR a b, .movRR a b] s
    let sOpt  := w52X86Exec [.movRR a b] s
    (sPing.regs = sOpt.regs ∧ sPing.mem = sOpt.mem ∧ sPing.flags = sOpt.flags) ∧
    (sDup.regs = sOpt.regs ∧ sDup.mem = sOpt.mem ∧ sDup.flags = sOpt.flags) ∧
    w52X86ByteLen (.movRR a b) < w52X86ByteLen (.movRR a b) + w52X86ByteLen (.movRR b a) := by
  refine ⟨⟨?_, rfl, rfl⟩, ⟨?_, rfl, rfl⟩, by simp [w52X86ByteLen]⟩
  · simp only [w52X86Exec, w52X86Step, updateReg_eq]
    funext g
    by_cases hgb : g = b
    · subst hgb
      by_cases hab : g = a
      · subst hab; simp [updateReg_eq]
      · rw [updateReg_eq, updateReg_ne _ _ hab]
    · rw [updateReg_ne _ _ hgb]
  · simp only [w52X86Exec, w52X86Step]
    by_cases hab : a = b
    · subst hab; simp [updateReg_eq, updateReg_self]
    · rw [updateReg_ne _ _ (Ne.symm hab), updateReg_overwrite]

/-- **Rule 204 (`X86DeadDefElim`)**:
    Any pure register definition writing only `dst` (plus optionally flags when flags are
    overwritten/dead) immediately before an unconditional overwrite of `dst` that does not
    depend on `dst` is dead and safely eliminated. -/
theorem rule204_x86_dead_def_elim (s : W52X86State) (dst : Gpr)
    (deadVal newVal : W) (deadFl : Option X86Flags) (owFl : Option X86Flags)
    (hFlagsDead : deadFl = none ∨ owFl.isSome = true) :
    let sDead : W52X86State :=
      { s with regs := updateReg s.regs dst deadVal, flags := deadFl.getD s.flags }
    let sOrig : W52X86State :=
      { sDead with regs := updateReg sDead.regs dst newVal, flags := owFl.getD sDead.flags }
    let sOpt : W52X86State :=
      { s with regs := updateReg s.regs dst newVal, flags := owFl.getD s.flags }
    sOrig.regs = sOpt.regs ∧ sOrig.mem = sOpt.mem ∧ sOrig.flags = sOpt.flags := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [updateReg_overwrite]
  · rcases hFlagsDead with rfl | hsome
    · rfl
    · cases owFl with
      | none => simp at hsome
      | some f => rfl

/-- **Rule 205 (`X86MovImmCompact`)**:
    Proves all three immediate-move compaction rules:
    1. `movImm64 dst imm` (`imm.toNat < 2^32`, 10 B) ≡ `movImm32Z dst (imm.setWidth 32)` (5–6 B).
    2. `movImm64 dst imm` (`imm = sext64 imm32`, 10 B) ≡ `movImm32S dst imm32` (7 B).
    3. `movImm32S dst imm32` (`imm32.msb = false`, 7 B) ≡ `movImm32Z dst imm32` (5–6 B). -/
theorem rule205_x86_mov_imm_compact (s : W52X86State) (dst : Gpr) :
    (∀ imm : W, imm.toNat < 2 ^ 32 →
      let s1 := w52X86Step (.movImm64 dst imm) s
      let s2 := w52X86Step (.movImm32Z dst (imm.setWidth 32)) s
      s1.regs = s2.regs ∧ s1.mem = s2.mem ∧ s1.flags = s2.flags ∧
      w52X86ByteLen (.movImm32Z dst (imm.setWidth 32)) < w52X86ByteLen (.movImm64 dst imm)) ∧
    (∀ imm32 : BitVec 32,
      let s1 := w52X86Step (.movImm64 dst (BitVec.signExtend 64 imm32)) s
      let s2 := w52X86Step (.movImm32S dst imm32) s
      s1.regs = s2.regs ∧ s1.mem = s2.mem ∧ s1.flags = s2.flags ∧
      w52X86ByteLen (.movImm32S dst imm32) < w52X86ByteLen (.movImm64 dst (BitVec.signExtend 64 imm32))) ∧
    (∀ imm32 : BitVec 32, imm32.msb = false →
      let s1 := w52X86Step (.movImm32S dst imm32) s
      let s2 := w52X86Step (.movImm32Z dst imm32) s
      s1.regs = s2.regs ∧ s1.mem = s2.mem ∧ s1.flags = s2.flags ∧
      w52X86ByteLen (.movImm32Z dst imm32) < w52X86ByteLen (.movImm32S dst imm32)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro imm hlt
    refine ⟨?_, rfl, rfl, ?_⟩
    · simp only [w52X86Step, bv64_zext32_of_lt imm hlt]
    · cases h : dst.isExt <;> simp [w52X86ByteLen, h]
  · intro imm32
    exact ⟨rfl, rfl, rfl, by simp [w52X86ByteLen]⟩
  · intro imm32 hnn
    refine ⟨?_, rfl, rfl, ?_⟩
    · simp only [w52X86Step, bv64_sext32_eq_zext32_of_nonneg imm32 hnn]
    · cases h : dst.isExt <;> simp [w52X86ByteLen, h]

/-- **Rule 206 (`X86AluImmCompactAndFold`)**:
    Proves both:
    1. Compaction: `aluRI32 op dst (sext32 imm8)` (7 B) ≡ `aluRI8 op dst imm8` (4 B) on exact
       `(regs, mem, flags)`.
    2. Mixed add/sub immediate folding: `[aluRI32 .add dst c1, aluRI32 .sub dst c2]` ≡
       `[aluRI32 .add dst (c1 - c2)]` whenever `sext64 c1 - sext64 c2 = sext64 (c1 - c2)`. -/
theorem rule206_x86_alu_imm_compact_and_fold (s : W52X86State) (dst : Gpr) :
    (∀ (op : AluOp) (imm8 : BitVec 8),
      let s1 := w52X86Step (.aluRI32 op dst (BitVec.signExtend 32 imm8)) s
      let s2 := w52X86Step (.aluRI8 op dst imm8) s
      s1.regs = s2.regs ∧ s1.mem = s2.mem ∧ s1.flags = s2.flags ∧
      w52X86ByteLen (.aluRI8 op dst imm8) < w52X86ByteLen (.aluRI32 op dst (BitVec.signExtend 32 imm8))) ∧
    (∀ (c1 c2 : BitVec 32),
      BitVec.signExtend 64 c1 - BitVec.signExtend 64 c2 = BitVec.signExtend 64 (c1 - c2) →
      let s1 := w52X86Exec [.aluRI32 .add dst c1, .aluRI32 .sub dst c2] s
      let s2 := w52X86Exec [.aluRI32 .add dst (c1 - c2)] s
      s1.regs = s2.regs ∧ s1.mem = s2.mem ∧
      w52X86ByteLen (.aluRI32 .add dst (c1 - c2)) <
        w52X86ByteLen (.aluRI32 .add dst c1) + w52X86ByteLen (.aluRI32 .sub dst c2)) := by
  refine ⟨?_, ?_⟩
  · intro op imm8
    refine ⟨?_, rfl, ?_, by simp [w52X86ByteLen]⟩
    · simp only [w52X86Step, bv64_sext_sext8_32]
    · simp only [w52X86Step, bv64_sext_sext8_32]
  · intro c1 c2 hsub
    refine ⟨?_, rfl, by simp [w52X86ByteLen]⟩
    simp only [w52X86Exec, w52X86Step, evalAluOp, updateReg_eq, updateReg_overwrite]
    rw [bv64_add_sub_assoc, hsub]

/-- **Rule 207 (`X86RedundantTestElim`)**:
    1. After bitwise `AND`/`OR`/`XOR`, `testSelf dst` is 100% redundant on ALL 4 flags
       (`zf, cf, sf, of_`) and `(regs, mem)`.
    2. After `ADD`/`SUB`, `testSelf dst` is redundant on `regs`, `mem`, `zf`, and `sf`
       (hence identical for `eq`/`ne` branches whenever `cf` and `of_` are dead). -/
theorem rule207_x86_redundant_test_elim (s : W52X86State) (dst src : Gpr) :
    (∀ op : AluOp, (op = .band ∨ op = .bor ∨ op = .bxor) →
      let s1 := w52X86Exec [.aluRR op dst src, .testSelf dst] s
      let s2 := w52X86Exec [.aluRR op dst src] s
      s1.regs = s2.regs ∧ s1.mem = s2.mem ∧ s1.flags = s2.flags) ∧
    (∀ op : AluOp,
      let s1 := w52X86Exec [.aluRR op dst src, .testSelf dst] s
      let s2 := w52X86Exec [.aluRR op dst src] s
      s1.regs = s2.regs ∧ s1.mem = s2.mem ∧
      s1.flags.zf = s2.flags.zf ∧ s1.flags.sf = s2.flags.sf ∧
      evalCond .eq s1.flags = evalCond .eq s2.flags ∧
      evalCond .ne s1.flags = evalCond .ne s2.flags) := by
  refine ⟨?_, ?_⟩
  · intro op hop
    rcases hop with rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, by simp [w52X86Exec, w52X86Step, w52FlagsOfAlu64, updateReg_eq]⟩
  · intro op
    cases op
    · simp [w52X86Exec, w52X86Step, w52FlagsOfAlu64, flagsOfTest, evalAluOp, evalCond, updateReg_eq]
    · simp [w52X86Exec, w52X86Step, w52FlagsOfAlu64, flagsOfSub, flagsOfTest, evalAluOp, evalCond,
        updateReg_eq, bv64_sub_eq_zero_iff]
    · simp [w52X86Exec, w52X86Step, w52FlagsOfAlu64, flagsOfTest, evalAluOp, evalCond, updateReg_eq]
    · simp [w52X86Exec, w52X86Step, w52FlagsOfAlu64, flagsOfTest, evalAluOp, evalCond, updateReg_eq]
    · simp [w52X86Exec, w52X86Step, w52FlagsOfAlu64, flagsOfTest, evalAluOp, evalCond, updateReg_eq]

/-- **Rule 208 (`X86ShortenNearBranch`)**:
    Shortening `jccRel32` (6 B) -> `jccRel8` (2 B) and `jmpRel32` (5 B) -> `jmpRel8` (2 B)
    when the target matches (`applyRel32 next32 rel32 = w52ApplyRel8 next8 rel8`) preserves
    taken target PC, `regs`, `mem`, `flags` and strictly shrinks bytes (`-4 B` / `-3 B`). -/
theorem rule208_x86_shorten_near_branch (s : W52X86State) :
    (∀ (cc : CondCode) (rel32 : BitVec 32) (rel8 : BitVec 8) (tgt : Nat),
      applyRel32 (s.pc + 6) rel32 = some tgt →
      w52ApplyRel8 (s.pc + 2) rel8 = some tgt →
      evalCond cc s.flags = true →
      let s1 := w52X86Step (.jccRel32 cc rel32) s
      let s2 := w52X86Step (.jccRel8 cc rel8) s
      s1.pc = s2.pc ∧ s1.regs = s2.regs ∧ s1.mem = s2.mem ∧ s1.flags = s2.flags ∧
      w52X86ByteLen (.jccRel8 cc rel8) < w52X86ByteLen (.jccRel32 cc rel32)) ∧
    (∀ (rel32 : BitVec 32) (rel8 : BitVec 8) (tgt : Nat),
      applyRel32 (s.pc + 5) rel32 = some tgt →
      w52ApplyRel8 (s.pc + 2) rel8 = some tgt →
      let s1 := w52X86Step (.jmpRel32 rel32) s
      let s2 := w52X86Step (.jmpRel8 rel8) s
      s1.pc = s2.pc ∧ s1.regs = s2.regs ∧ s1.mem = s2.mem ∧ s1.flags = s2.flags ∧
      w52X86ByteLen (.jmpRel8 rel8) < w52X86ByteLen (.jmpRel32 rel32)) := by
  refine ⟨?_, ?_⟩
  · intro cc rel32 rel8 tgt h32 h8 hcond
    simp [w52X86Step, w52X86ByteLen, h32, h8, hcond]
  · intro rel32 rel8 tgt h32 h8
    simp [w52X86Step, w52X86ByteLen, h32, h8]

/-- **Rule 209 (`X86JumpToNextElim`)**:
    `jmpRel32 0` (5 B) and `jmpRel8 0` (2 B) are exact fallthrough no-ops on `(regs, mem, flags)`
    and advance PC to `s.pc + len`. -/
theorem rule209_x86_jump_to_next_elim (s : W52X86State) :
    let s32 := w52X86Step (.jmpRel32 0#32) s
    let s8  := w52X86Step (.jmpRel8 0#8) s
    (s32.pc = s.pc + 5 ∧ s32.regs = s.regs ∧ s32.mem = s.mem ∧ s32.flags = s.flags) ∧
    (s8.pc = s.pc + 2 ∧ s8.regs = s.regs ∧ s8.mem = s.mem ∧ s8.flags = s.flags) := by
  have h32 : applyRel32 (s.pc + 5) 0#32 = some (s.pc + 5) := by
    unfold applyRel32
    have hz : (0#32 : BitVec 32).toInt = 0 := rfl
    simp [hz]; omega
  have h8 : w52ApplyRel8 (s.pc + 2) 0#8 = some (s.pc + 2) := by
    unfold w52ApplyRel8
    have hz : (0#8 : BitVec 8).toInt = 0 := rfl
    simp [hz]; omega
  exact ⟨by simp [w52X86Step, w52X86ByteLen, h32], by simp [w52X86Step, w52X86ByteLen, h8]⟩

/-- **Rule 210 (`X86ImulPow2Shift`)**:
    `[movImm64 tmp (1#64 <<< k), imulRR dst tmp]` (`tmp ≠ dst`, `k < 64`) agrees with
    `[shlImm8 dst k]` on `mem` and EVERY register `r ≠ tmp`, saving 10 bytes (`4 < 14`). -/
theorem rule210_x86_imul_pow2_shift (s : W52X86State) (dst tmp : Gpr) (k : UInt8)
    (hne : tmp ≠ dst) (hk : k.toNat < 64) :
    let sOrig := w52X86Exec [.movImm64 tmp (1#64 <<< k.toNat), .imulRR dst tmp] s
    let sOpt  := w52X86Exec [.shlImm8 dst k] s
    (∀ r : Gpr, r ≠ tmp → sOrig.regs r = sOpt.regs r) ∧
    sOrig.mem = sOpt.mem ∧
    w52X86ByteLen (.shlImm8 dst k) <
      w52X86ByteLen (.movImm64 tmp (1#64 <<< k.toNat)) + w52X86ByteLen (.imulRR dst tmp) := by
  have hmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk
  refine ⟨?_, rfl, by simp [w52X86ByteLen]⟩
  intro r hr
  simp only [w52X86Exec, w52X86Step, hmod]
  by_cases hrd : r = dst
  · subst hrd
    rw [updateReg_eq, updateReg_eq, updateReg_ne _ _ (Ne.symm hne), updateReg_eq]
    exact bv64_mul_pow2 (s.regs r) k.toNat hk
  · rw [updateReg_ne _ _ hrd, updateReg_ne _ _ hr, updateReg_ne _ _ hrd]

/-- **Rule 211 (`X86RedundantLoadSpillElim`)**:
    1. Same dst: `[loadSpill d1 off, loadSpill d1 off]` (`d1 ≠ .rbp`) ≡ `[loadSpill d1 off]` (`-4 B`).
    2. Diff dst: `[loadSpill d1 off, loadSpill d2 off]` (`d1 ≠ .rbp`) ≡ `[loadSpill d1 off, movRR d2 d1]` (`-1 B`). -/
theorem rule211_x86_redundant_load_spill_elim (s : W52X86State) (off : W) (d1 d2 : Gpr)
    (hbp : d1 ≠ .rbp) :
    let sSameOrig := w52X86Exec [.loadSpill d1 off, .loadSpill d1 off] s
    let sSameOpt  := w52X86Exec [.loadSpill d1 off] s
    let sDiffOrig := w52X86Exec [.loadSpill d1 off, .loadSpill d2 off] s
    let sDiffOpt  := w52X86Exec [.loadSpill d1 off, .movRR d2 d1] s
    (sSameOrig.regs = sSameOpt.regs ∧ sSameOrig.mem = sSameOpt.mem ∧ sSameOrig.flags = sSameOpt.flags) ∧
    (sDiffOrig.regs = sDiffOpt.regs ∧ sDiffOrig.mem = sDiffOpt.mem ∧ sDiffOrig.flags = sDiffOpt.flags) ∧
    w52X86ByteLen (.loadSpill d1 off) + w52X86ByteLen (.movRR d2 d1) <
      w52X86ByteLen (.loadSpill d1 off) + w52X86ByteLen (.loadSpill d2 off) := by
  refine ⟨⟨?_, rfl, rfl⟩, ⟨?_, rfl, rfl⟩, by simp [w52X86ByteLen]⟩
  · simp only [w52X86Exec, w52X86Step, updateReg_ne _ _ (Ne.symm hbp), updateReg_overwrite]
  · simp only [w52X86Exec, w52X86Step, updateReg_ne _ _ (Ne.symm hbp), updateReg_eq]

/-- **Rule 212 (`X86DeadSpillStoreElim`)**:
    Two consecutive stores to the same spill slot `[rbp - off]` reduce to the second store
    on exact `(regs, mem, flags)`, saving 4 bytes (`4 < 8`). -/
theorem rule212_x86_dead_spill_store_elim (s : W52X86State) (off : W) (src1 src2 : Gpr) :
    let sOrig := w52X86Exec [.storeSpill off src1, .storeSpill off src2] s
    let sOpt  := w52X86Exec [.storeSpill off src2] s
    sOrig.regs = sOpt.regs ∧ sOrig.mem = sOpt.mem ∧ sOrig.flags = sOpt.flags ∧
    w52X86ByteLen (.storeSpill off src2) <
      w52X86ByteLen (.storeSpill off src1) + w52X86ByteLen (.storeSpill off src2) := by
  refine ⟨rfl, ?_, rfl, by simp [w52X86ByteLen]⟩
  simp only [w52X86Exec, w52X86Step, writeMem64Le_overwrite_same]

/-! ### Wave 52 x86-64 Fail-Closed Negative Controls -/

/-- Negative Control W52-x86-1: An intervening `loadSpill` between two stores to the same slot
    BLOCKS dead spill-store elimination (deleting the first store changes `rax` from `1` to `0`). -/
theorem neg_w52_x86_intervening_load_blocks_dead_spill_store :
    let s0 : W52X86State :=
      { pc := 0
        regs := fun | .rbp => 0x1000#64 | .rdi => 1#64 | .rsi => 2#64 | _ => 0#64
        mem := fun _ => 0
        flags := X86Flags.zero }
    let sOrig := w52X86Exec [.storeSpill 8#64 .rdi, .loadSpill .rax 8#64, .storeSpill 8#64 .rsi] s0
    let sBad  := w52X86Exec [.loadSpill .rax 8#64, .storeSpill 8#64 .rsi] s0
    sOrig.regs .rax = 1#64 ∧ sBad.regs .rax = 0#64 ∧ sOrig.regs .rax ≠ sBad.regs .rax := by
  refine ⟨by decide, by decide, by decide⟩

/-- Negative Control W52-x86-2: Live `CF` flag blocks eliminating `testSelf` after `ADD`
    (`0xFFFFFFFFFFFFFFFF + 1` sets `CF = true` on `ADD`, whereas `TEST` clears `CF = false`). -/
theorem neg_w52_x86_live_cf_blocks_add_test_elim :
    let s0 : W52X86State :=
      { pc := 0
        regs := fun | .rax => 0xFFFFFFFFFFFFFFFF#64 | .rdi => 1#64 | _ => 0#64
        mem := fun _ => 0
        flags := X86Flags.zero }
    let sWithTest := w52X86Exec [.aluRR .add .rax .rdi, .testSelf .rax] s0
    let sNoTest   := w52X86Exec [.aluRR .add .rax .rdi] s0
    evalCond .ult sWithTest.flags = false ∧
    evalCond .ult sNoTest.flags = true ∧
    sWithTest.flags ≠ sNoTest.flags := by
  refine ⟨by decide, by decide, by decide⟩

/-- Negative Control W52-x86-3: Signed negative 32-bit immediate (`0x80000000`) CANNOT be
    compacted from `movImm32S` to `movImm32Z` (`0xFFFFFFFF80000000 ≠ 0x0000000080000000`). -/
theorem neg_w52_x86_neg_imm32_blocks_mov_zext_compact :
    BitVec.signExtend 64 (0x80000000#32) ≠ BitVec.zeroExtend 64 (0x80000000#32) := by
  decide

/-! ============================================================================
    SECTION 8: Wave 52 Corpus-Firing AArch64 Rewrite Rules (IDs 220–228) + Controls
    ============================================================================ -/

/-- Architectural AArch64 register index (`X0..X30` modeled as `Fin 31`, SP explicit). -/
abbrev W52A64Reg := Fin 31

/-- Architectural AArch64 state for Wave 52 corpus peephole & stack-forwarding proofs. -/
structure W52A64State where
  pc   : Nat
  regs : W52A64Reg → W
  sp   : W
  mem  : Mem
  nzcv : BitVec 4

def w52A64UpdateReg (regs : W52A64Reg → W) (dst : W52A64Reg) (val : W) : W52A64Reg → W :=
  fun r => if r == dst then val else regs r

private theorem w52A64UpdateReg_eq (regs : W52A64Reg → W) (dst : W52A64Reg) (val : W) :
    w52A64UpdateReg regs dst val dst = val := by simp [w52A64UpdateReg]

private theorem w52A64UpdateReg_ne (regs : W52A64Reg → W) {dst r : W52A64Reg} (val : W) (h : r ≠ dst) :
    w52A64UpdateReg regs dst val r = regs r := by simp [w52A64UpdateReg, beq_false_of_ne h]

private theorem w52A64UpdateReg_overwrite (regs : W52A64Reg → W) (dst : W52A64Reg) (v1 v2 : W) :
    w52A64UpdateReg (w52A64UpdateReg regs dst v1) dst v2 = w52A64UpdateReg regs dst v2 := by
  funext g
  by_cases h : g = dst
  · subst h; simp [w52A64UpdateReg_eq]
  · rw [w52A64UpdateReg_ne _ _ h, w52A64UpdateReg_ne _ _ h, w52A64UpdateReg_ne _ _ h]

private theorem w52A64UpdateReg_self (regs : W52A64Reg → W) (dst : W52A64Reg) :
    w52A64UpdateReg regs dst (regs dst) = regs := by
  funext g
  by_cases h : g = dst
  · subst h; simp [w52A64UpdateReg_eq]
  · rw [w52A64UpdateReg_ne _ _ h]

/-- Exact AArch64 `MOVZ rd, #imm16, LSL #(16 * hw)` 64-bit value. -/
def w52A64MovzVal (imm16 : BitVec 16) (hw : Fin 4) : W :=
  BitVec.zeroExtend 64 imm16 <<< (16 * hw.val)

/-- Exact AArch64 `MOVK rd, #imm16, LSL #(16 * hw)` 64-bit value (preserves other 3 halfwords). -/
def w52A64MovkVal (cur : W) (imm16 : BitVec 16) (hw : Fin 4) : W :=
  (cur &&& ~~~((0xFFFF#64 : W) <<< (16 * hw.val))) |||
    (BitVec.zeroExtend 64 imm16 <<< (16 * hw.val))

private theorem w52A64Movk_zero_after_movz (imm16 : BitVec 16) (hw1 hw2 : Fin 4) (hne : hw1 ≠ hw2) :
    w52A64MovkVal (w52A64MovzVal imm16 hw1) 0#16 hw2 = w52A64MovzVal imm16 hw1 := by
  have hvalNe : hw1.val ≠ hw2.val := fun h => hne (Fin.ext h)
  have h1 : hw1.val < 4 := hw1.isLt
  have h2 : hw2.val < 4 := hw2.isLt
  have hmask : ∀ k : Fin 64, (0xFFFF#64 : W).getLsbD k.val = decide (k.val < 16) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [w52A64MovkVal, w52A64MovzVal, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Bool.and_false, Bool.or_false]
  by_cases hIn1 : 16 * hw1.val ≤ i ∧ i < 16 * hw1.val + 16
  · have hOut2 : ¬ (16 * hw2.val ≤ i ∧ i < 16 * hw2.val + 16) := by omega
    by_cases hlt2 : i < 16 * hw2.val
    · simp [hlt2]
    · have hsub64 : i - 16 * hw2.val < 64 := by omega
      have hsub16 : ¬ (i - 16 * hw2.val < 16) := by omega
      have hm := hmask ⟨i - 16 * hw2.val, hsub64⟩
      simp [hlt2, hm, hsub16]
  · by_cases hlt1 : i < 16 * hw1.val
    · simp [hlt1]
    · have hzero : imm16.getLsbD (i - 16 * hw1.val) = false := bv_getLsbD_ge imm16 _ (by omega)
      simp [hlt1, hzero]

/-- Wave 52 AArch64 instruction subset (fixed 4-byte instructions). -/
inductive W52A64Inst where
  | branchRel4 (byteOffset : Int)
  | movRR      (dst src : W52A64Reg)
  | movz       (dst : W52A64Reg) (imm16 : BitVec 16) (hw : Fin 4)
  | movk       (dst : W52A64Reg) (imm16 : BitVec 16) (hw : Fin 4)
  | strU64     (rt : W52A64Reg) (off : W)
  | ldrU64     (rt : W52A64Reg) (off : W)
  | aluUse     (dst lhs rhs : W52A64Reg) (op : AluOp)
  | subsRR     (dst lhs rhs : W52A64Reg)
  deriving DecidableEq, Repr

def w52A64Step (ins : W52A64Inst) (s : W52A64State) : W52A64State :=
  match ins with
  | .branchRel4 byteOff =>
    let tgt : Int := (s.pc : Int) + byteOff
    { s with pc := if 0 ≤ tgt then tgt.toNat else s.pc + 4 }
  | .movRR dst src =>
    { s with pc := s.pc + 4, regs := w52A64UpdateReg s.regs dst (s.regs src) }
  | .movz dst imm16 hw =>
    { s with pc := s.pc + 4, regs := w52A64UpdateReg s.regs dst (w52A64MovzVal imm16 hw) }
  | .movk dst imm16 hw =>
    { s with pc := s.pc + 4, regs := w52A64UpdateReg s.regs dst (w52A64MovkVal (s.regs dst) imm16 hw) }
  | .strU64 rt off =>
    { s with pc := s.pc + 4, mem := writeMem64Le s.mem (s.sp + off) (s.regs rt) }
  | .ldrU64 rt off =>
    { s with pc := s.pc + 4, regs := w52A64UpdateReg s.regs rt (readMem64Le s.mem (s.sp + off)) }
  | .aluUse dst lhs rhs op =>
    { s with pc := s.pc + 4, regs := w52A64UpdateReg s.regs dst (evalAluOp op (s.regs lhs) (s.regs rhs)) }
  | .subsRR dst lhs rhs =>
    let a := s.regs lhs
    let b := s.regs rhs
    let res := a - b
    let fl : BitVec 4 :=
      (if res.msb then 8#4 else 0#4) ||| (if res == 0#64 then 4#4 else 0#4)
    { s with pc := s.pc + 4, regs := w52A64UpdateReg s.regs dst res, nzcv := fl }

def w52A64Exec : List W52A64Inst → W52A64State → W52A64State
  | [], s => s
  | ins :: rest, s => w52A64Exec rest (w52A64Step ins s)

/-- Substitute `oldR` -> `newR` in source operands of an AArch64 ALU consumer instruction. -/
def w52A64SubstAlu (dst lhs rhs oldR newR : W52A64Reg) (op : AluOp) : W52A64Inst :=
  .aluUse dst (if lhs == oldR then newR else lhs) (if rhs == oldR then newR else rhs) op

/-- **Rule 220 (`A64BranchToNextElim`)**:
    `B +4` advances PC by 4 bytes with zero architectural state mutation (equivalent to `[]`, `-4 B`). -/
theorem rule220_a64_branch_to_next_elim (s : W52A64State) :
    let s1 := w52A64Step (.branchRel4 4) s
    s1.pc = s.pc + 4 ∧ s1.regs = s.regs ∧ s1.sp = s.sp ∧ s1.mem = s.mem ∧ s1.nzcv = s.nzcv := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [w52A64Step]
  have hge : (0 : Int) ≤ (s.pc : Int) + 4 := by omega
  simp only [hge, ↓reduceIte]
  omega

/-- **Rule 221 (`A64StrLdrSameElim`)**:
    `[strU64 r1 off, ldrU64 r1 off]` ≡ `[strU64 r1 off]` on exact `(regs, sp, mem, nzcv)` (`-4 B`). -/
theorem rule221_a64_str_ldr_same_elim (s : W52A64State) (r1 : W52A64Reg) (off : W) :
    let sOrig := w52A64Exec [.strU64 r1 off, .ldrU64 r1 off] s
    let sOpt  := w52A64Exec [.strU64 r1 off] s
    sOrig.regs = sOpt.regs ∧ sOrig.sp = sOpt.sp ∧ sOrig.mem = sOpt.mem ∧ sOrig.nzcv = sOpt.nzcv := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [w52A64Exec, w52A64Step, readMem64Le_writeMem64Le_eq, w52A64UpdateReg_self]

/-- **Rule 222 (`A64StrLdrForwardUseElim`)**:
    Covers BOTH 3-inst `[str r1 off, ldr r2 off, use(r2)] -> [str r1 off, use(r1)]` AND
    4-inst `[str r1 off, ldr r2 off, mid, use(r2)] -> [str r1 off, mid, use(r1)]`
    (for any straight-line `mid` preserving `r1, r2, sp` and independent of `r2`):
    exact agreement on `mem`, `sp`, `nzcv`, and ALL registers `r ≠ r2` (and ALL registers
    including `r2` whenever `dst = r2` overwrites `r2`)! -/
theorem rule222_a64_str_ldr_forward_use_elim (s : W52A64State)
    (r1 r2 dst lhs rhs : W52A64Reg) (off : W) (op : AluOp) :
    -- Case A (3-instruction window)
    (let sOrig := w52A64Exec [.strU64 r1 off, .ldrU64 r2 off, .aluUse dst lhs rhs op] s
     let sOpt  := w52A64Exec [.strU64 r1 off, w52A64SubstAlu dst lhs rhs r2 r1 op] s
     (∀ r : W52A64Reg, (r ≠ r2 ∨ dst = r2) → sOrig.regs r = sOpt.regs r) ∧
     sOrig.sp = sOpt.sp ∧ sOrig.mem = sOpt.mem ∧ sOrig.nzcv = sOpt.nzcv) ∧
    -- Case B (4-instruction window with independent middle instruction `mid`)
    (∀ (mid : W52A64State → W52A64State),
      (∀ st1 st2 : W52A64State,
        (∀ r, r ≠ r2 → st1.regs r = st2.regs r) →
        st1.sp = st2.sp → st1.mem = st2.mem → st1.nzcv = st2.nzcv →
        (∀ r, r ≠ r2 → (mid st1).regs r = (mid st2).regs r) ∧
        (mid st1).regs r2 = st1.regs r2 ∧
        (mid st1).regs r1 = st1.regs r1 ∧
        (mid st1).sp = (mid st2).sp ∧ (mid st1).mem = (mid st2).mem ∧ (mid st1).nzcv = (mid st2).nzcv) →
      let s1 := w52A64Step (.aluUse dst lhs rhs op) (mid (w52A64Exec [.strU64 r1 off, .ldrU64 r2 off] s))
      let s2 := w52A64Step (w52A64SubstAlu dst lhs rhs r2 r1 op) (mid (w52A64Exec [.strU64 r1 off] s))
      (∀ r : W52A64Reg, (r ≠ r2 ∨ dst = r2) → s1.regs r = s2.regs r) ∧
      s1.sp = s2.sp ∧ s1.mem = s2.mem ∧ s1.nzcv = s2.nzcv) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, rfl, rfl, rfl⟩
    intro r hr
    simp only [w52A64Exec, w52A64Step, w52A64SubstAlu, readMem64Le_writeMem64Le_eq]
    have hval : ∀ x : W52A64Reg,
        w52A64UpdateReg s.regs r2 (s.regs r1) x = s.regs (if x == r2 then r1 else x) := by
      intro x
      by_cases hx : x = r2
      · subst hx; simp [w52A64UpdateReg_eq]
      · simp [beq_false_of_ne hx, w52A64UpdateReg_ne _ _ hx]
    by_cases hrd : r = dst
    · subst hrd; simp [w52A64UpdateReg_eq, hval]
    · have hne2 : r ≠ r2 := by rcases hr with h | h; exact h; exact fun h2 => hrd (h2.trans h.symm)
      rw [w52A64UpdateReg_ne _ _ hrd, w52A64UpdateReg_ne _ _ hrd, w52A64UpdateReg_ne _ _ hne2]
  · intro mid hmid
    have hpre : ∀ r, r ≠ r2 →
        (w52A64Exec [.strU64 r1 off, .ldrU64 r2 off] s).regs r = (w52A64Exec [.strU64 r1 off] s).regs r := by
      intro r hr
      simp [w52A64Exec, w52A64Step, w52A64UpdateReg_ne _ _ hr]
    obtain ⟨hmidR, hmidKeep2, hmidKeep1, hmidSp, hmidMem, hmidNz⟩ :=
      hmid _ _ hpre rfl rfl rfl
    have hval : ∀ x : W52A64Reg,
        (mid (w52A64Exec [.strU64 r1 off, .ldrU64 r2 off] s)).regs x =
        (mid (w52A64Exec [.strU64 r1 off] s)).regs (if x == r2 then r1 else x) := by
      intro x
      by_cases hx : x = r2
      · subst hx
        simp only [beq_self_eq_true, ↓reduceIte, hmidKeep2]
        have h1 : (w52A64Exec [.strU64 r1 off, .ldrU64 x off] s).regs x = s.regs r1 := by
          simp [w52A64Exec, w52A64Step, readMem64Le_writeMem64Le_eq, w52A64UpdateReg_eq]
        have h2 : (mid (w52A64Exec [.strU64 r1 off] s)).regs r1 = s.regs r1 := by
          by_cases h12 : r1 = x
          · subst h12
            have hmidSame := hmid (w52A64Exec [.strU64 r1 off] s) (w52A64Exec [.strU64 r1 off] s)
              (fun _ _ => rfl) rfl rfl rfl
            simpa [w52A64Exec, w52A64Step] using hmidSame.2.2.1
          · rw [← hmidR r1 h12, hmidKeep1]
            simp [w52A64Exec, w52A64Step, w52A64UpdateReg_ne _ _ h12]
        rw [h1, h2]
      · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
        exact hmidR x hx
    refine ⟨?_, hmidSp, hmidMem, hmidNz⟩
    intro r hr
    simp only [w52A64Step, w52A64SubstAlu]
    by_cases hrd : r = dst
    · subst hrd; simp [w52A64UpdateReg_eq, hval]
    · have hne2 : r ≠ r2 := by rcases hr with h | h; exact h; exact fun h2 => hrd (h2.trans h.symm)
      rw [w52A64UpdateReg_ne _ _ hrd, w52A64UpdateReg_ne _ _ hrd]
      exact hmidR r hne2

/-- **Rule 223 (`A64DeadDefElim`)**:
    A pure AArch64 register definition to `rd` immediately followed by an unconditional overwrite
    of `rd` (with `nzcv` preserved or dead) is eliminated identically. -/
theorem rule223_a64_dead_def_elim (s : W52A64State) (rd : W52A64Reg)
    (deadVal newVal : W) (deadNzcv : Option (BitVec 4)) (owNzcv : Option (BitVec 4))
    (hNzDead : deadNzcv = none ∨ owNzcv.isSome = true) :
    let sDead : W52A64State :=
      { s with regs := w52A64UpdateReg s.regs rd deadVal, nzcv := deadNzcv.getD s.nzcv }
    let sOrig : W52A64State :=
      { sDead with regs := w52A64UpdateReg sDead.regs rd newVal, nzcv := owNzcv.getD sDead.nzcv }
    let sOpt : W52A64State :=
      { s with regs := w52A64UpdateReg s.regs rd newVal, nzcv := owNzcv.getD s.nzcv }
    sOrig.regs = sOpt.regs ∧ sOrig.sp = sOpt.sp ∧ sOrig.mem = sOpt.mem ∧ sOrig.nzcv = sOpt.nzcv := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp only [w52A64UpdateReg_overwrite]
  · rcases hNzDead with rfl | hsome
    · rfl
    · cases owNzcv with
      | none => simp at hsome
      | some f => rfl

/-- **Rule 224 (`A64DeadStackStoreElim`)**:
    A stack store `strU64 r1 off` overwritten by `strU64 r2 off` across an intervening pure
    computation `mid` that preserves `sp` and neither reads nor writes `[sp + off]` is dead
    and safely eliminated (`-4 B`). -/
theorem rule224_a64_dead_stack_store_elim (s : W52A64State) (r1 r2 : W52A64Reg) (off : W)
    (mid : W52A64State → W52A64State)
    (hmid : ∀ st1 st2 : W52A64State,
      st1.regs = st2.regs → st1.sp = st2.sp → st1.nzcv = st2.nzcv →
      (∀ a : W, (∀ k : Nat, k < 8 → a ≠ st1.sp + off + BitVec.ofNat 64 k) → st1.mem a = st2.mem a) →
      (mid st1).regs = (mid st2).regs ∧
      (mid st1).sp = st1.sp ∧ (mid st2).sp = st2.sp ∧
      (mid st1).nzcv = (mid st2).nzcv ∧
      (∀ a : W, (∀ k : Nat, k < 8 → a ≠ st1.sp + off + BitVec.ofNat 64 k) →
        (mid st1).mem a = (mid st2).mem a)) :
    let sOrig := w52A64Step (.strU64 r2 off) (mid (w52A64Step (.strU64 r1 off) s))
    let sOpt  := w52A64Step (.strU64 r2 off) (mid s)
    sOrig.regs = sOpt.regs ∧ sOrig.sp = sOpt.sp ∧ sOrig.mem = sOpt.mem ∧ sOrig.nzcv = sOpt.nzcv := by
  have hmemOut : ∀ a : W, (∀ k : Nat, k < 8 → a ≠ s.sp + off + BitVec.ofNat 64 k) →
      (w52A64Step (.strU64 r1 off) s).mem a = s.mem a := by
    intro a ha
    exact writeMem64Le_outside s.mem (s.sp + off) (s.regs r1) a ha
  obtain ⟨hR, hSp1, hSp2, hNz, hMem⟩ := hmid (w52A64Step (.strU64 r1 off) s) s rfl rfl rfl hmemOut
  have hSp1' : (mid (w52A64Step (.strU64 r1 off) s)).sp = s.sp := hSp1
  refine ⟨hR, hSp1'.trans hSp2.symm, ?_, hNz⟩
  change writeMem64Le (mid (w52A64Step (.strU64 r1 off) s)).mem
      ((mid (w52A64Step (.strU64 r1 off) s)).sp + off)
      ((mid (w52A64Step (.strU64 r1 off) s)).regs r2) =
    writeMem64Le (mid s).mem ((mid s).sp + off) ((mid s).regs r2)
  rw [hSp1', hSp2, hR]
  funext a
  unfold writeMem64Le
  by_cases h0 : a == s.sp + off
  · simp [h0]
  by_cases h1 : a == s.sp + off + 1#64
  · simp [h0, h1]
  by_cases h2 : a == s.sp + off + 2#64
  · simp [h0, h1, h2]
  by_cases h3 : a == s.sp + off + 3#64
  · simp [h0, h1, h2, h3]
  by_cases h4 : a == s.sp + off + 4#64
  · simp [h0, h1, h2, h3, h4]
  by_cases h5 : a == s.sp + off + 5#64
  · simp [h0, h1, h2, h3, h4, h5]
  by_cases h6 : a == s.sp + off + 6#64
  · simp [h0, h1, h2, h3, h4, h5, h6]
  by_cases h7 : a == s.sp + off + 7#64
  · simp [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]
  apply hMem a
  intro k hk
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hkCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [w52A64Step, BitVec.add_zero] using h0
  · simpa [w52A64Step] using h1
  · simpa [w52A64Step] using h2
  · simpa [w52A64Step] using h3
  · simpa [w52A64Step] using h4
  · simpa [w52A64Step] using h5
  · simpa [w52A64Step] using h6
  · simpa [w52A64Step] using h7

/-- **Rule 225 (`A64MovPingPongElim`)**:
    Both `[movRR a b, movRR b a]` and `[movRR a b, movRR a b]` reduce to `[movRR a b]` (`-4 B`). -/
theorem rule225_a64_mov_ping_pong_elim (s : W52A64State) (a b : W52A64Reg) :
    let sPing := w52A64Exec [.movRR a b, .movRR b a] s
    let sDup  := w52A64Exec [.movRR a b, .movRR a b] s
    let sOpt  := w52A64Exec [.movRR a b] s
    (sPing.regs = sOpt.regs ∧ sPing.sp = sOpt.sp ∧ sPing.mem = sOpt.mem ∧ sPing.nzcv = sOpt.nzcv) ∧
    (sDup.regs = sOpt.regs ∧ sDup.sp = sOpt.sp ∧ sDup.mem = sOpt.mem ∧ sDup.nzcv = sOpt.nzcv) := by
  refine ⟨⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩⟩
  · simp only [w52A64Exec, w52A64Step, w52A64UpdateReg_eq]
    funext g
    by_cases hgb : g = b
    · subst hgb
      by_cases hab : g = a
      · subst hab; simp [w52A64UpdateReg_eq]
      · rw [w52A64UpdateReg_eq, w52A64UpdateReg_ne _ _ hab]
    · rw [w52A64UpdateReg_ne _ _ hgb]
  · simp only [w52A64Exec, w52A64Step]
    by_cases hab : a = b
    · subst hab; simp [w52A64UpdateReg_eq, w52A64UpdateReg_self]
    · rw [w52A64UpdateReg_ne _ _ (Ne.symm hab), w52A64UpdateReg_overwrite]

/-- **Rule 226 (`A64MovzMovkZeroElim`)**:
    `[movz rd imm16 hw1, movk rd 0#16 hw2]` (`hw1 ≠ hw2`) ≡ `[movz rd imm16 hw1]`
    on exact `(regs, sp, mem, nzcv)` (`-4 B`). -/
theorem rule226_a64_movz_movk_zero_elim (s : W52A64State) (rd : W52A64Reg)
    (imm16 : BitVec 16) (hw1 hw2 : Fin 4) (hne : hw1 ≠ hw2) :
    let sOrig := w52A64Exec [.movz rd imm16 hw1, .movk rd 0#16 hw2] s
    let sOpt  := w52A64Exec [.movz rd imm16 hw1] s
    sOrig.regs = sOpt.regs ∧ sOrig.sp = sOpt.sp ∧ sOrig.mem = sOpt.mem ∧ sOrig.nzcv = sOpt.nzcv := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [w52A64Exec, w52A64Step, w52A64UpdateReg_eq, w52A64UpdateReg_overwrite,
    w52A64Movk_zero_after_movz imm16 hw1 hw2 hne]

/-- **Rule 227 (`A64RedundantLdrElim`)**:
    `[ldrU64 r off, ldrU64 r off]` ≡ `[ldrU64 r off]` on exact `(regs, sp, mem, nzcv)` (`-4 B`). -/
theorem rule227_a64_redundant_ldr_elim (s : W52A64State) (r : W52A64Reg) (off : W) :
    let sOrig := w52A64Exec [.ldrU64 r off, .ldrU64 r off] s
    let sOpt  := w52A64Exec [.ldrU64 r off] s
    sOrig.regs = sOpt.regs ∧ sOrig.sp = sOpt.sp ∧ sOrig.mem = sOpt.mem ∧ sOrig.nzcv = sOpt.nzcv := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [w52A64Exec, w52A64Step, w52A64UpdateReg_overwrite]

/-- **Rule 228 (`A64MovRegForwardUseElim`)**:
    `[movRR dst src, aluUse useDst lhs rhs op]` agrees with
    `[aluUse useDst (lhs[dst↦src]) (rhs[dst↦src]) op]` on `sp`, `mem`, `nzcv`, and EVERY
    register `r ≠ dst` (and EVERY register including `dst` when `useDst = dst`) (`-4 B`). -/
theorem rule228_a64_mov_reg_forward_use_elim (s : W52A64State)
    (dst src useDst lhs rhs : W52A64Reg) (op : AluOp) :
    let sOrig := w52A64Exec [.movRR dst src, .aluUse useDst lhs rhs op] s
    let sOpt  := w52A64Exec [w52A64SubstAlu useDst lhs rhs dst src op] s
    (∀ r : W52A64Reg, (r ≠ dst ∨ useDst = dst) → sOrig.regs r = sOpt.regs r) ∧
    sOrig.sp = sOpt.sp ∧ sOrig.mem = sOpt.mem ∧ sOrig.nzcv = sOpt.nzcv := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r hr
  simp only [w52A64Exec, w52A64Step, w52A64SubstAlu]
  have hval : ∀ x : W52A64Reg,
      w52A64UpdateReg s.regs dst (s.regs src) x = s.regs (if x == dst then src else x) := by
    intro x
    by_cases hx : x = dst
    · subst hx; simp [w52A64UpdateReg_eq]
    · simp [beq_false_of_ne hx, w52A64UpdateReg_ne _ _ hx]
  by_cases hru : r = useDst
  · subst hru; simp [w52A64UpdateReg_eq, hval]
  · have hne : r ≠ dst := by rcases hr with h | h; exact h; exact fun h2 => hru (h2.trans h.symm)
    rw [w52A64UpdateReg_ne _ _ hru, w52A64UpdateReg_ne _ _ hru, w52A64UpdateReg_ne _ _ hne]

/-! ### Wave 52 AArch64 Fail-Closed Negative Controls -/

/-- Negative Control W52-A64-1: An intervening `ldrU64` blocks eliminating the earlier
    `strU64` to the same stack slot (observable load value changes from `0xCAFE` to `0`). -/
theorem neg_w52_a64_intervening_ldr_blocks_dead_stack_store :
    let r0 : W52A64Reg := ⟨0, by omega⟩
    let r1 : W52A64Reg := ⟨1, by omega⟩
    let r2 : W52A64Reg := ⟨2, by omega⟩
    let s0 : W52A64State :=
      { pc := 0
        regs := fun r => if r == r0 then 0xCAFE#64 else if r == r1 then 0xBEEF#64 else 0#64
        sp := 0x2000#64, mem := fun _ => 0, nzcv := 0#4 }
    let sOrig := w52A64Exec [.strU64 r0 0#64, .ldrU64 r2 0#64, .strU64 r1 0#64] s0
    let sBad  := w52A64Exec [.ldrU64 r2 0#64, .strU64 r1 0#64] s0
    sOrig.regs r2 = 0xCAFE#64 ∧ sBad.regs r2 = 0#64 ∧ sOrig.regs r2 ≠ sBad.regs r2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Negative Control W52-A64-2: Partial `MOVK` (`hw1 = hw2` OR non-`MOVZ` prior value)
    BLOCKS `A64MovzMovkZeroElim` (`movk rd, #0` genuinely zeroes a non-zero halfword!). -/
theorem neg_w52_a64_partial_movk_blocks_movz_zero_elim :
    w52A64MovkVal (w52A64MovzVal 0x1234#16 ⟨0, by omega⟩) 0#16 ⟨0, by omega⟩ ≠
      w52A64MovzVal 0x1234#16 ⟨0, by omega⟩ ∧
    w52A64MovkVal 0xABCD000000000000#64 0#16 ⟨3, by omega⟩ ≠ 0xABCD000000000000#64 := by
  exact ⟨by decide, by decide⟩

/-- Negative Control W52-A64-3: Live `NZCV` flags block eliminating a flag-setting `SUBS`
    even when its destination register is immediately overwritten. -/
theorem neg_w52_a64_live_nzcv_blocks_dead_subs_elim :
    let r0 : W52A64Reg := ⟨0, by omega⟩
    let r1 : W52A64Reg := ⟨1, by omega⟩
    let s0 : W52A64State :=
      { pc := 0
        regs := fun r => if r == r0 then 5#64 else 5#64
        sp := 0x2000#64, mem := fun _ => 0, nzcv := 0#4 }
    let sOrig := w52A64Exec [.subsRR r0 r0 r1, .movz r0 9#16 ⟨0, by omega⟩] s0
    let sBad  := w52A64Exec [.movz r0 9#16 ⟨0, by omega⟩] s0
    sOrig.regs = sBad.regs ∧ sOrig.nzcv = 4#4 ∧ sBad.nzcv = 0#4 ∧ sOrig.nzcv ≠ sBad.nzcv := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp only [w52A64Exec, w52A64Step, w52A64UpdateReg_overwrite]

/-! ============================================================================
    SECTION 9: Exact Byte-Level Decoder for `ExtRewriteInst` (Scalar, VEX2,
               7-Byte EVEX `VPROLD`/`VPROLQ`) & Universal Roundtrip (`[P1-27c]`)
    ============================================================================ -/

/-- Decode a 2-bit packed SIMD register encoding (`0..3`) to `VReg`. -/
private def vregOfEnc : UInt8 → Option VReg
  | 0 => some .v0
  | 1 => some .v1
  | 2 => some .v2
  | 3 => some .v3
  | _ => none

private theorem vregOfEnc_enc (v : VReg) : vregOfEnc v.enc = some v := by
  cases v <;> rfl

/-- Decode x86-64 `0x0F 0x8x` Jcc second opcode byte back to `CondCode`. -/
private def decodeRwCondOpcode : UInt8 → Option CondCode
  | 0x84 => some .eq
  | 0x85 => some .ne
  | 0x82 => some .ult
  | 0x83 => some .uge
  | 0x86 => some .ule
  | 0x87 => some .ugt
  | 0x8C => some .slt
  | 0x8D => some .sge
  | 0x8E => some .sle
  | 0x8F => some .sgt
  | _    => none

private theorem decodeRwCondOpcode_encode (cc : CondCode) :
    decodeRwCondOpcode (rwCondOpcode cc) = some cc := by
  cases cc <;> rfl

/-- Decode 4 little-endian bytes to a `BitVec 32`. -/
private def extLe4ToBv32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec

/-- Decode 8 little-endian bytes to a 64-bit `W = BitVec 64`. -/
private def extLe8ToBv64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : W :=
  extLe4ToBv32 b4 b5 b6 b7 ++ extLe4ToBv32 b0 b1 b2 b3

/-- Encoding validity predicate for context-free single `ExtRewriteInst` encoding (`encodeExtInst`).
    Note: `.condBranch` carries a RIP-relative `rel32` displacement that depends on program layout
    and is encoded/decoded via program-level `encodeExtProg` / `decodeExtProg` under `extProgValidBranches`. -/
def extInstEncodable : ExtRewriteInst → Prop
  | .condBranch _ _ => False
  | _               => True

/-- Program-level branch-encoding validity predicate (`[R2-P0-3]`):
    total encoded byte length fits in signed 32-bit `rel32` (`< 2^31`) and every `.condBranch`
    targets an in-bounds instruction index `target ≤ prog.length` (where `prog.length` is exit). -/
def extProgValidBranches (prog : List ExtRewriteInst) : Prop :=
  extBytesLen prog < 2 ^ 31 ∧
  ∀ (i : Nat) (cc : CondCode) (target : Nat), prog[i]? = some (ExtRewriteInst.condBranch cc target) → target ≤ prog.length

/-- Helper decoding the body following a REX.W prefix (`rBit = REX.R`, `bBit = REX.B`). -/
private def decodeExtRexW (rBit bBit : Bool) : List UInt8 → Option (ExtRewriteInst × List UInt8)
  | 0x89 :: modrm :: rest =>
    let md := modrm &&& 0xC0
    let reg3 := (modrm >>> 3) &&& 0x07
    let rm3 := modrm &&& 0x07
    if md == 0xC0 then
      match Gpr.ofExtLow3 rBit reg3, Gpr.ofExtLow3 bBit rm3 with
      | some src, some dst => some (.movRR dst src, rest)
      | _, _ => none
    else if md == 0x00 && rm3 == 0x04 then
      match rest with
      | 0x24 :: rest2 =>
        match Gpr.ofExtLow3 bBit 0x04, Gpr.ofExtLow3 rBit reg3 with
        | some addrReg, some valReg => some (.storeMem addrReg valReg, rest2)
        | _, _ => none
      | _ => none
    else if md == 0x40 && rm3 == 0x05 then
      match rest with
      | 0x00 :: rest2 =>
        match Gpr.ofExtLow3 bBit 0x05, Gpr.ofExtLow3 rBit reg3 with
        | some addrReg, some valReg => some (.storeMem addrReg valReg, rest2)
        | _, _ => none
      | _ => none
    else if md == 0x00 && rm3 != 0x04 && rm3 != 0x05 then
      match Gpr.ofExtLow3 bBit rm3, Gpr.ofExtLow3 rBit reg3 with
      | some addrReg, some valReg => some (.storeMem addrReg valReg, rest)
      | _, _ => none
    else none
  | 0x8B :: modrm :: rest =>
    let md := modrm &&& 0xC0
    let reg3 := (modrm >>> 3) &&& 0x07
    let rm3 := modrm &&& 0x07
    if md == 0x00 && rm3 == 0x04 then
      match rest with
      | 0x24 :: rest2 =>
        match Gpr.ofExtLow3 rBit reg3, Gpr.ofExtLow3 bBit 0x04 with
        | some dst, some addrReg => some (.loadMem dst addrReg, rest2)
        | _, _ => none
      | _ => none
    else if md == 0x40 && rm3 == 0x05 then
      match rest with
      | 0x00 :: rest2 =>
        match Gpr.ofExtLow3 rBit reg3, Gpr.ofExtLow3 bBit 0x05 with
        | some dst, some addrReg => some (.loadMem dst addrReg, rest2)
        | _, _ => none
      | _ => none
    else if md == 0x00 && rm3 != 0x04 && rm3 != 0x05 then
      match Gpr.ofExtLow3 rBit reg3, Gpr.ofExtLow3 bBit rm3 with
      | some dst, some addrReg => some (.loadMem dst addrReg, rest)
      | _, _ => none
    else none
  | 0x01 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.addRR dst src, rest)
      | _, _ => none
    else none
  | 0x29 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.subRR dst src, rest)
      | _, _ => none
    else none
  | 0x21 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.andRR dst src, rest)
      | _, _ => none
    else none
  | 0x09 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.orRR dst src, rest)
      | _, _ => none
    else none
  | 0x31 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some src, some dst => some (.xorRR dst src, rest)
      | _, _ => none
    else none
  | 0x39 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some rhs, some lhs => some (.cmpRR lhs rhs, rest)
      | _, _ => none
    else none
  | 0x81 :: modrm :: i0 :: i1 :: i2 :: i3 :: rest =>
    if !rBit && (modrm &&& 0xC0) == 0xC0 then
      let ext := (modrm >>> 3) &&& 0x07
      let imm := extLe4ToBv32 i0 i1 i2 i3
      match Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some r =>
        if ext == 0x00 then some (.addImm r imm, rest)
        else if ext == 0x05 then some (.subImm r imm, rest)
        else if ext == 0x04 then some (.andImm r imm, rest)
        else if ext == 0x01 then some (.orImm r imm, rest)
        else if ext == 0x06 then some (.xorImm r imm, rest)
        else none
      | none => none
    else none
  | 0xC1 :: modrm :: imm :: rest =>
    if !rBit && (modrm &&& 0xC0) == 0xC0 then
      let ext := (modrm >>> 3) &&& 0x07
      match Gpr.ofExtLow3 bBit (modrm &&& 0x07) with
      | some r =>
        if ext == 0x04 then some (.shlImm8 r imm, rest)
        else if ext == 0x05 then some (.shrImm8 r imm, rest)
        else if ext == 0x00 then some (.rol64 r imm, rest)
        else none
      | none => none
    else none
  | 0xF7 :: modrm :: rest =>
    if !rBit && (modrm &&& 0xF8) == 0xD0 then
      (Gpr.ofExtLow3 bBit (modrm &&& 0x07)).map fun r => (.notR r, rest)
    else none
  | 0x0F :: op2 :: rest =>
    if !rBit && (op2 &&& 0xF8) == 0xC8 then
      (Gpr.ofExtLow3 bBit (op2 &&& 0x07)).map fun r => (.bswap64 r, rest)
    else none
  | op :: i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: rest =>
    if !rBit && (op &&& 0xF8) == 0xB8 then
      (Gpr.ofExtLow3 bBit (op &&& 0x07)).map fun dst =>
        (.movImm64 dst (extLe8ToBv64 i0 i1 i2 i3 i4 i5 i6 i7), rest)
    else none
  | _ => none

/-- Raw decoded x86-64 instruction prior to RIP-relative `rel32` branch-target resolution (`[R2-P0-3]`). -/
inductive RawExtInst where
  | nonBranch (ins : ExtRewriteInst)
  | condBranchRel32 (cc : CondCode) (rel32 : BitVec 32)
  deriving DecidableEq, Repr

/-- **Real Byte-Level Decoder (`decodeRawExtInst`, `[P1-27c]`, `[R2-P0-1]`, `[R2-P0-3]`):**
    Decodes ALL 30 `ExtRewriteInst` forms directly from raw x86-64 / VEX2 / 7-byte EVEX bytes:
    - Scalar (`nop`, `movRR`, `movZero`, `movImm64`, `*Imm`, `shl/shr/rol64`, `*RR`, `notR`,
      `bswap64`, `loadMem` w/ SIB/disp8, `storeMem` w/ SIB/disp8, `cmpRR`, `condBranch` w/ signed `rel32`, `ret`),
    - VEX2 (`0xC5 vvvv op modrm`: `vXorRR`, `vAndRR`, `vOrRR`) + 3-byte SSE `xorps` (`0x0F 0x57 /r`, `vZero`),
    - **7-byte EVEX** (`0x62, 0xF1, P1, 0x08, 0x72, ModRM, imm8`: `vRol32x4` `VPROLD` w/ `W=0`,
      `vRol64x2` `VPROLQ` w/ `W=1`).
    Fails closed (`none`) on ANY malformed, truncated (including 5-byte EVEX!), or unknown bytes. -/
def decodeRawExtInst : List UInt8 → Option (RawExtInst × List UInt8)
  | 0x90 :: rest => some (.nonBranch .nop, rest)
  | 0xC3 :: rest => some (.nonBranch .ret, rest)
  | 0x31 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match Gpr.ofExtLow3 false ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 false (modrm &&& 0x07) with
      | some r1, some r2 => if r1 == r2 then some (.nonBranch (.movZero r1), rest) else none
      | _, _ => none
    else none
  | 0x45 :: 0x31 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match Gpr.ofExtLow3 true ((modrm >>> 3) &&& 0x07), Gpr.ofExtLow3 true (modrm &&& 0x07) with
      | some r1, some r2 => if r1 == r2 then some (.nonBranch (.movZero r1), rest) else none
      | _, _ => none
    else none
  | 0xC5 :: vvvv :: op :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match vregOfEnc ((modrm >>> 3) &&& 0x07), vregOfEnc (modrm &&& 0x07) with
      | some dst, some src =>
        if vvvv == (0xF9 : UInt8) - (dst.enc <<< 3) then
          if op == 0xEF then some (.nonBranch (.vXorRR dst src), rest)
          else if op == 0xDB then some (.nonBranch (.vAndRR dst src), rest)
          else if op == 0xEB then some (.nonBranch (.vOrRR dst src), rest)
          else none
        else none
      | _, _ => none
    else none
  | 0x62 :: 0xF1 :: p1 :: 0x08 :: 0x72 :: modrm :: imm :: rest =>
    if (modrm &&& 0xF8) == 0xC8 then
      match vregOfEnc (modrm &&& 0x07) with
      | some v =>
        if p1 == (0x7D : UInt8) - (v.enc <<< 3) then some (.nonBranch (.vRol32x4 v imm), rest)
        else if p1 == (0xFD : UInt8) - (v.enc <<< 3) then some (.nonBranch (.vRol64x2 v imm), rest)
        else none
      | none => none
    else none
  | 0x0F :: 0x57 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match vregOfEnc ((modrm >>> 3) &&& 0x07), vregOfEnc (modrm &&& 0x07) with
      | some d1, some d2 => if d1 == d2 then some (.nonBranch (.vZero d1), rest) else none
      | _, _ => none
    else none
  | 0x0F :: op2 :: i0 :: i1 :: i2 :: i3 :: rest =>
    match decodeRwCondOpcode op2 with
    | some cc => some (.condBranchRel32 cc (extLe4ToBv32 i0 i1 i2 i3), rest)
    | none => none
  | 0x48 :: rest => (decodeExtRexW false false rest).map (fun (i, r) => (.nonBranch i, r))
  | 0x49 :: rest => (decodeExtRexW false true rest).map (fun (i, r) => (.nonBranch i, r))
  | 0x4C :: rest => (decodeExtRexW true false rest).map (fun (i, r) => (.nonBranch i, r))
  | 0x4D :: rest => (decodeExtRexW true true rest).map (fun (i, r) => (.nonBranch i, r))
  | _ => none

/-- Context-free single-instruction byte decoder (decodes all 29 non-branch `ExtRewriteInst` forms;
    returns `none` on RIP-relative `Jcc rel32` which requires program-level resolution via `decodeExtProg`). -/
def decodeExtInst (bs : List UInt8) : Option (ExtRewriteInst × List UInt8) :=
  match decodeRawExtInst bs with
  | some (.nonBranch ins, rest) => some (ins, rest)
  | _ => none

/-- Fuel-bounded raw program decoder tracking exact byte offsets `(startOff, nextOff, rawInst)`. -/
def decodeRawExtProgAux : Nat → Nat → List UInt8 → Option (List (Nat × Nat × RawExtInst))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, off, bs =>
    match decodeRawExtInst bs with
    | some (raw, rest) =>
      let len := bs.length - rest.length
      let nextOff := off + len
      match decodeRawExtProgAux fuel nextOff rest with
      | some entries => some ((off, nextOff, raw) :: entries)
      | none => none
    | none => none

/-- Look up an exact instruction boundary (or `endOff` for exit `entries.length`) for a resolved
    branch target byte offset `targetOff : Int`. Fails closed (`none`) on negative, out-of-range,
    or mid-instruction byte offsets (`[R2-P0-3]`). -/
def extFindPcAtOffsetAux (endOff : Nat) (targetOff : Int) :
    Nat → List (Nat × Nat × RawExtInst) → Option Nat
  | idx, [] => if targetOff == (endOff : Int) then some idx else none
  | idx, (startOff, _, _) :: rest =>
    if targetOff == (startOff : Int) then some idx
    else extFindPcAtOffsetAux endOff targetOff (idx + 1) rest

/-- Resolve all RIP-relative `Jcc rel32` displacements against the decoded instruction-boundary table. -/
def resolveRawExtEntries (allEntries : List (Nat × Nat × RawExtInst)) (endOff : Nat) :
    List (Nat × Nat × RawExtInst) → Option (List ExtRewriteInst)
  | [] => some []
  | (_, _, .nonBranch ins) :: rest =>
    (resolveRawExtEntries allEntries endOff rest).map (ins :: ·)
  | (_, nextOff, .condBranchRel32 cc rel32) :: rest =>
    match extFindPcAtOffsetAux endOff ((nextOff : Int) + rel32.toInt) 0 allEntries with
    | some tgtPc =>
      (resolveRawExtEntries allEntries endOff rest).map (.condBranch cc tgtPc :: ·)
    | none => none

/-- Full program byte decoder (`List UInt8 → Option (List ExtRewriteInst)`) resolving true
    x86-64 RIP-relative signed `rel32` branch displacements against exact instruction boundaries
    and failing closed on any mid-instruction or out-of-bounds target (`[R2-P0-3]`). -/
def decodeExtProg (bs : List UInt8) : Option (List ExtRewriteInst) :=
  match decodeRawExtProgAux bs.length 0 bs with
  | some entries => resolveRawExtEntries entries bs.length entries
  | none => none

-- Factored byte-level roundtrip helpers (strict 8 MiB `nanoda_bin`-safe)
private theorem decodeRawExtInst_rwRexW (reg rm : Gpr) (rest : List UInt8) :
    decodeRawExtInst (rwRexW reg rm :: rest) =
      (decodeExtRexW reg.isExt rm.isExt rest).map (fun (i, r) => (.nonBranch i, r)) := by
  unfold rwRexW
  cases reg.isExt <;> cases rm.isExt <;> rfl

private theorem decodeRawExtInst_rexW_imm (r : Gpr) (rest : List UInt8) :
    decodeRawExtInst ((if r.isExt then (0x49 : UInt8) else 0x48) :: rest) =
      (decodeExtRexW false r.isExt rest).map (fun (i, r) => (.nonBranch i, r)) := by
  cases r.isExt <;> rfl

private theorem ext_u8_eq_ofNat_toNat (x : UInt8) : UInt8.ofNat x.toNat = x := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change x.toNat % 256 = x.toNat
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem ext_gpr_low3_lt8 (g : Gpr) : g.low3.toNat < 8 := by
  cases g <;> decide

private theorem ext_modrm_rr_fin :
    ∀ (x y : Fin 8),
      let a := UInt8.ofNat x.val
      let b := UInt8.ofNat y.val
      (((0xC0 : UInt8) ||| (a <<< 3) ||| b) &&& 0xC0) = 0xC0 ∧
      ((((0xC0 : UInt8) ||| (a <<< 3) ||| b) >>> 3) &&& 0x07) = a ∧
      (((0xC0 : UInt8) ||| (a <<< 3) ||| b) &&& 0x07) = b := by
  decide

private theorem ext_mod00_fin :
    ∀ (x y : Fin 8),
      let a := UInt8.ofNat x.val
      let b := UInt8.ofNat y.val
      (((a <<< 3) ||| b) &&& 0xC0) = 0x00 ∧
      ((((a <<< 3) ||| b) >>> 3) &&& 0x07) = a ∧
      (((a <<< 3) ||| b) &&& 0x07) = b := by
  decide

private theorem ext_mod01_rm5_fin :
    ∀ (x : Fin 8),
      let a := UInt8.ofNat x.val
      (((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) &&& 0xC0) = 0x40 ∧
      ((((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) >>> 3) &&& 0x07) = a ∧
      (((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) &&& 0x07) = 0x05 := by
  decide

private theorem ext_modrm_rr_fields (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    (((0xC0 : UInt8) ||| (a <<< 3) ||| b) &&& 0xC0) = 0xC0 ∧
    ((((0xC0 : UInt8) ||| (a <<< 3) ||| b) >>> 3) &&& 0x07) = a ∧
    (((0xC0 : UInt8) ||| (a <<< 3) ||| b) &&& 0x07) = b := by
  have h := ext_modrm_rr_fin ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩
  simpa only [ext_u8_eq_ofNat_toNat] using h

private theorem ext_mod00_fields (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    (((a <<< 3) ||| b) &&& 0xC0) = 0x00 ∧
    ((((a <<< 3) ||| b) >>> 3) &&& 0x07) = a ∧
    (((a <<< 3) ||| b) &&& 0x07) = b := by
  have h := ext_mod00_fin ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩
  simpa only [ext_u8_eq_ofNat_toNat] using h

private theorem ext_mod01_rm5_fields (a : UInt8) (ha : a.toNat < 8) :
    (((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) &&& 0xC0) = 0x40 ∧
    ((((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) >>> 3) &&& 0x07) = a ∧
    (((0x40 : UInt8) ||| (a <<< 3) ||| 0x05) &&& 0x07) = 0x05 := by
  have h := ext_mod01_rm5_fin ⟨a.toNat, ha⟩
  simpa only [ext_u8_eq_ofNat_toNat] using h

private theorem extLe4ToBv32_u32ToLeBytes (v : BitVec 32) :
    extLe4ToBv32
      (UInt8.ofBitVec (v.extractLsb' 0 8))
      (UInt8.ofBitVec (v.extractLsb' 8 8))
      (UInt8.ofBitVec (v.extractLsb' 16 8))
      (UInt8.ofBitVec (v.extractLsb' 24 8)) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extLe4ToBv32, BitVec.getLsbD_append, UInt8.toBitVec_ofBitVec,
    BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have h1 : i - 8 < 8 := by omega
      have h2 : 8 + (i - 8) = i := by omega
      simp [h8, h1, h2]
    · by_cases h24 : i < 24
      · have h1 : ¬ (i - 8 < 8) := by omega
        have h2 : i - 8 - 8 < 8 := by omega
        have h3 : 16 + (i - 8 - 8) = i := by omega
        simp [h8, h1, h2, h3]
      · have h1 : ¬ (i - 8 < 8) := by omega
        have h2 : ¬ (i - 8 - 8 < 8) := by omega
        have h3 : i - 8 - 8 - 8 < 8 := by omega
        have h4 : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [h8, h1, h2, h3, h4]

private theorem extLe8ToBv64_extract (v : W) :
    extLe8ToBv64
      (UInt8.ofBitVec ((v.extractLsb' 0 32).extractLsb' 0 8))
      (UInt8.ofBitVec ((v.extractLsb' 0 32).extractLsb' 8 8))
      (UInt8.ofBitVec ((v.extractLsb' 0 32).extractLsb' 16 8))
      (UInt8.ofBitVec ((v.extractLsb' 0 32).extractLsb' 24 8))
      (UInt8.ofBitVec ((v.extractLsb' 32 32).extractLsb' 0 8))
      (UInt8.ofBitVec ((v.extractLsb' 32 32).extractLsb' 8 8))
      (UInt8.ofBitVec ((v.extractLsb' 32 32).extractLsb' 16 8))
      (UInt8.ofBitVec ((v.extractLsb' 32 32).extractLsb' 24 8)) = v := by
  unfold extLe8ToBv64
  rw [extLe4ToBv32_u32ToLeBytes, extLe4ToBv32_u32ToLeBytes]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h32 : i < 32
  · simp [h32]
  · have h1 : i - 32 < 32 := by omega
    have h2 : 32 + (i - 32) = i := by omega
    simp [h32, h1, h2]

-- Per-family roundtrip lemmas (factored so `nanoda_bin` stays strictly < 8 MiB!)
private theorem decodeExt_movImm64_bytes (dst : Gpr) (i0 i1 i2 i3 i4 i5 i6 i7 : UInt8) (rest : List UInt8) :
    decodeExtRexW false dst.isExt (((0xB8 : UInt8) + dst.low3) :: i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: rest) =
      some (.movImm64 dst (extLe8ToBv64 i0 i1 i2 i3 i4 i5 i6 i7), rest) := by
  cases dst <;> rfl

private theorem decodeExt_aluImm_bytes (r : Gpr) (i0 i1 i2 i3 : UInt8) (rest : List UInt8) :
    decodeExtRexW false r.isExt (0x81 :: ((0xC0 : UInt8) + r.low3) :: i0 :: i1 :: i2 :: i3 :: rest) =
      some (.addImm r (extLe4ToBv32 i0 i1 i2 i3), rest) ∧
    decodeExtRexW false r.isExt (0x81 :: ((0xE8 : UInt8) + r.low3) :: i0 :: i1 :: i2 :: i3 :: rest) =
      some (.subImm r (extLe4ToBv32 i0 i1 i2 i3), rest) ∧
    decodeExtRexW false r.isExt (0x81 :: ((0xE0 : UInt8) + r.low3) :: i0 :: i1 :: i2 :: i3 :: rest) =
      some (.andImm r (extLe4ToBv32 i0 i1 i2 i3), rest) ∧
    decodeExtRexW false r.isExt (0x81 :: ((0xC8 : UInt8) + r.low3) :: i0 :: i1 :: i2 :: i3 :: rest) =
      some (.orImm r (extLe4ToBv32 i0 i1 i2 i3), rest) ∧
    decodeExtRexW false r.isExt (0x81 :: ((0xF0 : UInt8) + r.low3) :: i0 :: i1 :: i2 :: i3 :: rest) =
      some (.xorImm r (extLe4ToBv32 i0 i1 i2 i3), rest) := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem decodeRawExt_shift_not_bswap (r : Gpr) (imm : UInt8) (rest : List UInt8) :
    decodeRawExtInst (encodeExtInst (.shlImm8 r imm) ++ rest) = some (.nonBranch (.shlImm8 r imm), rest) ∧
    decodeRawExtInst (encodeExtInst (.shrImm8 r imm) ++ rest) = some (.nonBranch (.shrImm8 r imm), rest) ∧
    decodeRawExtInst (encodeExtInst (.rol64 r imm) ++ rest) = some (.nonBranch (.rol64 r imm), rest) ∧
    decodeRawExtInst (encodeExtInst (.notR r) ++ rest) = some (.nonBranch (.notR r), rest) ∧
    decodeRawExtInst (encodeExtInst (.bswap64 r) ++ rest) = some (.nonBranch (.bswap64 r), rest) ∧
    decodeRawExtInst (encodeExtInst (.movZero r) ++ rest) = some (.nonBranch (.movZero r), rest) := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem decodeRawExt_rr_cases (dst src : Gpr) (rest : List UInt8) :
    decodeRawExtInst (encodeExtInst (.movRR dst src) ++ rest) = some (.nonBranch (.movRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.addRR dst src) ++ rest) = some (.nonBranch (.addRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.subRR dst src) ++ rest) = some (.nonBranch (.subRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.andRR dst src) ++ rest) = some (.nonBranch (.andRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.orRR dst src) ++ rest) = some (.nonBranch (.orRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.xorRR dst src) ++ rest) = some (.nonBranch (.xorRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.cmpRR dst src) ++ rest) = some (.nonBranch (.cmpRR dst src), rest) := by
  have hrm := ext_modrm_rr_fields src.low3 dst.low3 (ext_gpr_low3_lt8 src) (ext_gpr_low3_lt8 dst)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [encodeExtInst, rwModRmRR, List.cons_append, List.nil_append,
      decodeRawExtInst_rwRexW, decodeExtRexW, hrm.1, hrm.2.1, hrm.2.2,
      Gpr.ofExtLow3_eq, beq_self_eq_true, ↓reduceIte, Option.map_some]

private theorem decodeRawExt_loadMem (dst addrReg : Gpr) (rest : List UInt8) :
    decodeRawExtInst (encodeExtInst (.loadMem dst addrReg) ++ rest) = some (.nonBranch (.loadMem dst addrReg), rest) := by
  have h00_4 := ext_mod00_fields dst.low3 0x04 (ext_gpr_low3_lt8 dst) (by decide)
  have h01_5 := ext_mod01_rm5_fields dst.low3 (ext_gpr_low3_lt8 dst)
  have h00_a := ext_mod00_fields dst.low3 addrReg.low3 (ext_gpr_low3_lt8 dst) (ext_gpr_low3_lt8 addrReg)
  by_cases h4 : addrReg.low3 = 4
  · have h2 := Gpr.ofExtLow3_eq addrReg; rw [h4] at h2
    simp only [encodeExtInst, h4, beq_self_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, decodeRawExtInst_rwRexW, decodeExtRexW,
      h00_4.1, h00_4.2.1, h00_4.2.2, Gpr.ofExtLow3_eq, h2, Bool.and_self, Option.map_some]
  · have h4f : (addrReg.low3 == 4) = false := beq_false_of_ne h4
    by_cases h5 : addrReg.low3 = 5
    · have h2 := Gpr.ofExtLow3_eq addrReg; rw [h5] at h2
      simp only [encodeExtInst, h5, show ((5 : UInt8) == 4) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, decodeRawExtInst_rwRexW, decodeExtRexW,
        h01_5.1, h01_5.2.1, h01_5.2.2, Gpr.ofExtLow3_eq, h2, Bool.and_self, Option.map_some]
      rfl
    · have h5f : (addrReg.low3 == 5) = false := beq_false_of_ne h5
      have h4n : (addrReg.low3 != 4) = true := bne_iff_ne.mpr h4
      have h5n : (addrReg.low3 != 5) = true := bne_iff_ne.mpr h5
      simp only [encodeExtInst, h4f, h5f, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, decodeRawExtInst_rwRexW, decodeExtRexW,
        h00_a.1, h00_a.2.1, h00_a.2.2, h4n, h5n, Gpr.ofExtLow3_eq,
        beq_self_eq_true, Bool.and_false, Bool.and_true, Option.map_some]

private theorem decodeRawExt_storeMem (addrReg valReg : Gpr) (rest : List UInt8) :
    decodeRawExtInst (encodeExtInst (.storeMem addrReg valReg) ++ rest) = some (.nonBranch (.storeMem addrReg valReg), rest) := by
  have h00_4 := ext_mod00_fields valReg.low3 0x04 (ext_gpr_low3_lt8 valReg) (by decide)
  have h01_5 := ext_mod01_rm5_fields valReg.low3 (ext_gpr_low3_lt8 valReg)
  have h00_a := ext_mod00_fields valReg.low3 addrReg.low3 (ext_gpr_low3_lt8 valReg) (ext_gpr_low3_lt8 addrReg)
  by_cases h4 : addrReg.low3 = 4
  · have h2 := Gpr.ofExtLow3_eq addrReg; rw [h4] at h2
    simp only [encodeExtInst, h4, beq_self_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, decodeRawExtInst_rwRexW, decodeExtRexW,
      h00_4.1, h00_4.2.1, h00_4.2.2, Gpr.ofExtLow3_eq, h2, Bool.and_self, Option.map_some]
    rfl
  · have h4f : (addrReg.low3 == 4) = false := beq_false_of_ne h4
    by_cases h5 : addrReg.low3 = 5
    · have h2 := Gpr.ofExtLow3_eq addrReg; rw [h5] at h2
      simp only [encodeExtInst, h5, show ((5 : UInt8) == 4) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, decodeRawExtInst_rwRexW, decodeExtRexW,
        h01_5.1, h01_5.2.1, h01_5.2.2, Gpr.ofExtLow3_eq, h2, Bool.and_self, Option.map_some]
      rfl
    · have h5f : (addrReg.low3 == 5) = false := beq_false_of_ne h5
      have h4n : (addrReg.low3 != 4) = true := bne_iff_ne.mpr h4
      have h5n : (addrReg.low3 != 5) = true := bne_iff_ne.mpr h5
      simp only [encodeExtInst, h4f, h5f, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, decodeRawExtInst_rwRexW, decodeExtRexW,
        h00_a.1, h00_a.2.1, h00_a.2.2, h4n, h5n, Gpr.ofExtLow3_eq,
        beq_self_eq_true, Bool.and_false, Bool.and_true, Option.map_some]
      rfl

private theorem decodeRawExt_simd_vex2_evex (dst src : VReg) (imm : UInt8) (rest : List UInt8) :
    decodeRawExtInst (encodeExtInst (.vXorRR dst src) ++ rest) = some (.nonBranch (.vXorRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.vAndRR dst src) ++ rest) = some (.nonBranch (.vAndRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.vOrRR dst src) ++ rest) = some (.nonBranch (.vOrRR dst src), rest) ∧
    decodeRawExtInst (encodeExtInst (.vZero dst) ++ rest) = some (.nonBranch (.vZero dst), rest) ∧
    decodeRawExtInst (encodeExtInst (.vRol32x4 dst imm) ++ rest) = some (.nonBranch (.vRol32x4 dst imm), rest) ∧
    decodeRawExtInst (encodeExtInst (.vRol64x2 dst imm) ++ rest) = some (.nonBranch (.vRol64x2 dst imm), rest) := by
  cases dst <;> cases src <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem decodeRawExt_condBranch_bytes (cc : CondCode) (i0 i1 i2 i3 : UInt8) (rest : List UInt8) :
    decodeRawExtInst (0x0F :: rwCondOpcode cc :: i0 :: i1 :: i2 :: i3 :: rest) =
      some (.condBranchRel32 cc (extLe4ToBv32 i0 i1 i2 i3), rest) := by
  cases cc <;> rfl

private theorem decodeRawExt_condBranchAt (prog : List ExtRewriteInst) (pc : Nat)
    (cc : CondCode) (target : Nat) (rest : List UInt8) :
    decodeRawExtInst (encodeExtInstAt prog pc (.condBranch cc target) ++ rest) =
      some (.condBranchRel32 cc (extRel32 prog pc target), rest) := by
  simp only [encodeExtInstAt, u32ToLeBytes, List.cons_append, List.nil_append,
    decodeRawExt_condBranch_bytes, extLe4ToBv32_u32ToLeBytes]

private def rawOfExtInstAt (prog : List ExtRewriteInst) (pc : Nat) : ExtRewriteInst → RawExtInst
  | .condBranch cc target => .condBranchRel32 cc (extRel32 prog pc target)
  | ins => .nonBranch ins

private theorem decodeRawExtInst_encodeExtInstAt (prog : List ExtRewriteInst) (pc : Nat)
    (insn : ExtRewriteInst) (rest : List UInt8) :
    decodeRawExtInst (encodeExtInstAt prog pc insn ++ rest) =
      some (rawOfExtInstAt prog pc insn, rest) := by
  cases insn with
  | nop => rfl
  | ret => rfl
  | movRR dst src => exact (decodeRawExt_rr_cases dst src rest).1
  | addRR dst src => exact (decodeRawExt_rr_cases dst src rest).2.1
  | subRR dst src => exact (decodeRawExt_rr_cases dst src rest).2.2.1
  | andRR dst src => exact (decodeRawExt_rr_cases dst src rest).2.2.2.1
  | orRR dst src  => exact (decodeRawExt_rr_cases dst src rest).2.2.2.2.1
  | xorRR dst src => exact (decodeRawExt_rr_cases dst src rest).2.2.2.2.2.1
  | cmpRR lhs rhs => exact (decodeRawExt_rr_cases lhs rhs rest).2.2.2.2.2.2
  | movZero dst => exact (decodeRawExt_shift_not_bswap dst 0 rest).2.2.2.2.2
  | shlImm8 r imm => exact (decodeRawExt_shift_not_bswap r imm rest).1
  | shrImm8 r imm => exact (decodeRawExt_shift_not_bswap r imm rest).2.1
  | rol64 r imm => exact (decodeRawExt_shift_not_bswap r imm rest).2.2.1
  | notR r => exact (decodeRawExt_shift_not_bswap r 0 rest).2.2.2.1
  | bswap64 r => exact (decodeRawExt_shift_not_bswap r 0 rest).2.2.2.2.1
  | movImm64 dst imm =>
    simp only [encodeExtInstAt, encodeExtInst, rawOfExtInstAt, u32ToLeBytes, List.append_assoc,
      List.cons_append, List.nil_append, decodeRawExtInst_rexW_imm, decodeExt_movImm64_bytes,
      extLe8ToBv64_extract, Option.map_some]
  | addImm r imm =>
    simp only [encodeExtInstAt, encodeExtInst, rawOfExtInstAt, u32ToLeBytes, List.append_assoc,
      List.cons_append, List.nil_append, decodeRawExtInst_rexW_imm,
      (decodeExt_aluImm_bytes r _ _ _ _ rest).1, extLe4ToBv32_u32ToLeBytes, Option.map_some]
  | subImm r imm =>
    simp only [encodeExtInstAt, encodeExtInst, rawOfExtInstAt, u32ToLeBytes, List.append_assoc,
      List.cons_append, List.nil_append, decodeRawExtInst_rexW_imm,
      (decodeExt_aluImm_bytes r _ _ _ _ rest).2.1, extLe4ToBv32_u32ToLeBytes, Option.map_some]
  | andImm r imm =>
    simp only [encodeExtInstAt, encodeExtInst, rawOfExtInstAt, u32ToLeBytes, List.append_assoc,
      List.cons_append, List.nil_append, decodeRawExtInst_rexW_imm,
      (decodeExt_aluImm_bytes r _ _ _ _ rest).2.2.1, extLe4ToBv32_u32ToLeBytes, Option.map_some]
  | orImm r imm =>
    simp only [encodeExtInstAt, encodeExtInst, rawOfExtInstAt, u32ToLeBytes, List.append_assoc,
      List.cons_append, List.nil_append, decodeRawExtInst_rexW_imm,
      (decodeExt_aluImm_bytes r _ _ _ _ rest).2.2.2.1, extLe4ToBv32_u32ToLeBytes, Option.map_some]
  | xorImm r imm =>
    simp only [encodeExtInstAt, encodeExtInst, rawOfExtInstAt, u32ToLeBytes, List.append_assoc,
      List.cons_append, List.nil_append, decodeRawExtInst_rexW_imm,
      (decodeExt_aluImm_bytes r _ _ _ _ rest).2.2.2.2, extLe4ToBv32_u32ToLeBytes, Option.map_some]
  | vXorRR dst src => exact (decodeRawExt_simd_vex2_evex dst src 0 rest).1
  | vAndRR dst src => exact (decodeRawExt_simd_vex2_evex dst src 0 rest).2.1
  | vOrRR dst src  => exact (decodeRawExt_simd_vex2_evex dst src 0 rest).2.2.1
  | vZero dst      => exact (decodeRawExt_simd_vex2_evex dst .v0 0 rest).2.2.2.1
  | vRol32x4 v imm => exact (decodeRawExt_simd_vex2_evex v .v0 imm rest).2.2.2.2.1
  | vRol64x2 v imm => exact (decodeRawExt_simd_vex2_evex v .v0 imm rest).2.2.2.2.2
  | loadMem dst addrReg => exact decodeRawExt_loadMem dst addrReg rest
  | storeMem addrReg valReg => exact decodeRawExt_storeMem addrReg valReg rest
  | condBranch cc target => exact decodeRawExt_condBranchAt prog pc cc target rest

/-- **Universal Single-Instruction Byte-Level Roundtrip (`decodeExtInst_encodeExtInst_roundtrip`, `[P1-27c]`):**
    For EVERY non-branch `insn : ExtRewriteInst` (scalar, VEX2, 3-byte SSE `xorps`, AND 7-byte EVEX
    `VPROLD`/`VPROLQ`) satisfying `extInstEncodable insn` and ANY trailing bytes `rest`,
    `decodeExtInst (encodeExtInst insn ++ rest) = some (insn, rest)`. -/
theorem decodeExtInst_encodeExtInst_roundtrip (insn : ExtRewriteInst) (rest : List UInt8)
    (henc : extInstEncodable insn) :
    decodeExtInst (encodeExtInst insn ++ rest) = some (insn, rest) := by
  have h := decodeRawExtInst_encodeExtInstAt [] 0 insn rest
  cases insn with
  | condBranch _ _ => exact False.elim henc
  | _ =>
    simp only [encodeExtInstAt, rawOfExtInstAt] at h
    simp only [decodeExtInst, h]

private theorem encodeExtInst_length_pos (ins : ExtRewriteInst) :
    0 < (encodeExtInst ins).length := by
  cases ins <;> simp only [encodeExtInst] <;> (try split) <;> (try split) <;> simp [u32ToLeBytes]

private theorem encodeExtProgAux_length_ge (prog : List ExtRewriteInst) :
    ∀ (pc : Nat) (suffix : List ExtRewriteInst),
      suffix.length ≤ (encodeExtProgAux prog pc suffix).length
  | _, [] => Nat.le_refl 0
  | pc, ins :: rest => by
    simp only [encodeExtProgAux, List.length_append, List.length_cons, encodeExtInstAt_length]
    have hpos := encodeExtInst_length_pos ins
    have ih := encodeExtProgAux_length_ge prog (pc + 1) rest
    omega

private def expectedRawEntries (prog : List ExtRewriteInst) :
    Nat → Nat → List ExtRewriteInst → List (Nat × Nat × RawExtInst)
  | _, _, [] => []
  | pc, off, ins :: rest =>
    let nextOff := off + (encodeExtInst ins).length
    (off, nextOff, rawOfExtInstAt prog pc ins) :: expectedRawEntries prog (pc + 1) nextOff rest

private theorem decodeRawExtProgAux_encode (prog : List ExtRewriteInst) :
    ∀ (pc off fuel : Nat) (suffix : List ExtRewriteInst),
      suffix.length ≤ fuel →
      decodeRawExtProgAux fuel off (encodeExtProgAux prog pc suffix) =
        some (expectedRawEntries prog pc off suffix)
  | _, _, fuel, [], _ => by cases fuel <;> rfl
  | _, _, 0, _ :: _, hle => by simp at hle
  | pc, off, fuel + 1, ins :: rest, hle => by
    have hpos := encodeExtInst_length_pos ins
    have hlenIns := encodeExtInstAt_length prog pc ins
    have hne : encodeExtInstAt prog pc ins ++ encodeExtProgAux prog (pc + 1) rest ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_append, List.length_nil] at hlen
      omega
    have hdec := decodeRawExtInst_encodeExtInstAt prog pc ins (encodeExtProgAux prog (pc + 1) rest)
    have hsub : (encodeExtInstAt prog pc ins ++ encodeExtProgAux prog (pc + 1) rest).length -
        (encodeExtProgAux prog (pc + 1) rest).length = (encodeExtInst ins).length := by
      rw [List.length_append, hlenIns]; omega
    have ih := decodeRawExtProgAux_encode prog (pc + 1) (off + (encodeExtInst ins).length) fuel rest
      (by simp at hle; omega)
    cases hbytes : encodeExtInstAt prog pc ins ++ encodeExtProgAux prog (pc + 1) rest with
    | nil => exact absurd hbytes hne
    | cons b bs =>
      have hdec' : decodeRawExtInst (b :: bs) =
          some (rawOfExtInstAt prog pc ins, encodeExtProgAux prog (pc + 1) rest) := by
        rw [← hbytes]; exact hdec
      have hsub' : (b :: bs).length - (encodeExtProgAux prog (pc + 1) rest).length =
          (encodeExtInst ins).length := by
        rw [← hbytes]; exact hsub
      change decodeRawExtProgAux (fuel + 1) off (encodeExtInstAt prog pc ins ++ encodeExtProgAux prog (pc + 1) rest) =
        some ((off, off + (encodeExtInst ins).length, rawOfExtInstAt prog pc ins) ::
          expectedRawEntries prog (pc + 1) (off + (encodeExtInst ins).length) rest)
      rw [hbytes]
      simp only [decodeRawExtProgAux, hdec', hsub', ih]

private theorem extByteOffset_le_extBytesLen (prog : List ExtRewriteInst) (k : Nat) :
    extByteOffset prog k ≤ extBytesLen prog := by
  have h := congrArg extBytesLen (List.take_append_drop k prog)
  rw [extBytesLen_append] at h
  unfold extByteOffset
  omega

private theorem extByteOffset_strict_mono (prog : List ExtRewriteInst) {i j : Nat}
    (hij : i < j) (hj : j ≤ prog.length) :
    extByteOffset prog i < extByteOffset prog j := by
  induction prog generalizing i j with
  | nil => simp at hj; omega
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [extByteOffset, List.take_zero, List.take_succ_cons, extBytesLen_nil, extBytesLen_cons]
        have hpos := encodeExtInst_length_pos x
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [extByteOffset, List.take_succ_cons, extBytesLen_cons]
        have hlt := ih (i := i') (j := j') (by omega) (by simp at hj; omega)
        unfold extByteOffset at hlt
        omega

private theorem extByteOffset_end (prog : List ExtRewriteInst) :
    extByteOffset prog prog.length = extBytesLen prog := by
  simp [extByteOffset]

private theorem extByteOffset_succ (prog : List ExtRewriteInst) (pc : Nat) (ins : ExtRewriteInst)
    (hget : prog[pc]? = some ins) :
    extByteOffset prog (pc + 1) = extByteOffset prog pc + (encodeExtInst ins).length := by
  induction prog generalizing pc with
  | nil => simp at hget
  | cons x xs ih =>
    cases pc with
    | zero =>
      simp at hget; subst hget
      simp [extByteOffset, extBytesLen_cons, extBytesLen_nil]
    | succ pc' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [extByteOffset, List.take_succ_cons, extBytesLen_cons]
      have h := ih pc' hget
      unfold extByteOffset at h
      omega

private theorem bv32_toInt_ofInt_in_range (d : Int)
    (hlo : -(2 ^ 31 : Int) ≤ d) (hhi : d < (2 ^ 31 : Int)) :
    (BitVec.ofInt 32 d).toInt = d := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem extRel32_resolve_exact (prog : List ExtRewriteInst) (pc target : Nat)
    (hlen : extBytesLen prog < 2 ^ 31) :
    (extByteOffset prog (pc + 1) : Int) + (extRel32 prog pc target).toInt =
      (extByteOffset prog target : Int) := by
  have h1 := extByteOffset_le_extBytesLen prog target
  have h2 := extByteOffset_le_extBytesLen prog (pc + 1)
  unfold extRel32
  rw [bv32_toInt_ofInt_in_range _ (by omega) (by omega)]
  omega

private theorem extFindPcAtOffsetAux_expected (prog : List ExtRewriteInst) :
    ∀ (pc target : Nat) (suffix : List ExtRewriteInst),
      prog.drop pc = suffix →
      pc ≤ target → target ≤ prog.length →
      extFindPcAtOffsetAux (extBytesLen prog) (extByteOffset prog target : Int) pc
        (expectedRawEntries prog pc (extByteOffset prog pc) suffix) = some target
  | pc, target, [], hdrop, hle, hbound => by
    have hpc : prog.length ≤ pc := by
      have := congrArg List.length hdrop
      simp at this; omega
    have hEq : target = pc := by omega
    subst hEq
    have hpcEq : target = prog.length := by omega
    subst hpcEq
    simp [expectedRawEntries, extFindPcAtOffsetAux, extByteOffset_end]
  | pc, target, ins :: rest, hdrop, hle, hbound => by
    have hlt : pc < prog.length := by
      have := congrArg List.length hdrop
      simp at this; omega
    have hget : prog[pc]? = some ins := by
      have h0 : (prog.drop pc)[0]? = some ins := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      exact h0
    have hdrop' : prog.drop (pc + 1) = rest := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    have hsucc := extByteOffset_succ prog pc ins hget
    simp only [expectedRawEntries, extFindPcAtOffsetAux]
    by_cases hEq : target = pc
    · subst hEq; simp
    · have hlt2 : pc < target := by omega
      have hmono := extByteOffset_strict_mono prog hlt2 hbound
      have hne : ((extByteOffset prog target : Int) == (extByteOffset prog pc : Int)) = false := by
        apply beq_false_of_ne; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ← hsucc]
      exact extFindPcAtOffsetAux_expected prog (pc + 1) target rest hdrop' (by omega) hbound

private theorem resolveRawExtEntries_expected (prog : List ExtRewriteInst)
    (hlen : extBytesLen prog < 2 ^ 31)
    (hbr : ∀ (i : Nat) (cc : CondCode) (target : Nat), prog[i]? = some (ExtRewriteInst.condBranch cc target) → target ≤ prog.length) :
    ∀ (pc : Nat) (suffix : List ExtRewriteInst),
      prog.drop pc = suffix →
      resolveRawExtEntries (expectedRawEntries prog 0 0 prog) (extBytesLen prog)
        (expectedRawEntries prog pc (extByteOffset prog pc) suffix) = some suffix
  | _, [], _ => rfl
  | pc, ins :: rest, hdrop => by
    have hget : prog[pc]? = some ins := by
      have h0 : (prog.drop pc)[0]? = some ins := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      exact h0
    have hdrop' : prog.drop (pc + 1) = rest := by
      have htail := congrArg List.tail hdrop
      simpa [List.tail_drop] using htail
    have hsucc := extByteOffset_succ prog pc ins hget
    have ih := resolveRawExtEntries_expected prog hlen hbr (pc + 1) rest hdrop'
    rw [hsucc] at ih
    cases ins with
    | condBranch cc target =>
      have htgt : target ≤ prog.length := hbr pc cc target hget
      have hres := extRel32_resolve_exact prog pc target hlen
      have hfind := extFindPcAtOffsetAux_expected prog 0 target prog rfl (Nat.zero_le _) htgt
      simp only [show extByteOffset prog 0 = 0 from rfl] at hfind
      simp only [expectedRawEntries, rawOfExtInstAt, resolveRawExtEntries, ← hsucc, hres, hfind]
      rw [hsucc, ih]
      rfl
    | _ =>
      simp only [expectedRawEntries, rawOfExtInstAt, resolveRawExtEntries, ih, Option.map_some]

/-- **Universal Full-Program Byte Roundtrip (`decodeExtProg_encodeExtProg_roundtrip`, `[P1-27c]`, `[R2-P0-3]`):**
    Every `List ExtRewriteInst` program with valid branch targets (`extProgValidBranches prog`)
    encodes with TRUE RIP-relative signed `rel32` byte displacements and roundtrips identically
    through `decodeExtProg (encodeExtProg prog) = some prog`. -/
theorem decodeExtProg_encodeExtProg_roundtrip (prog : List ExtRewriteInst)
    (hvalid : extProgValidBranches prog) :
    decodeExtProg (encodeExtProg prog) = some prog := by
  obtain ⟨hlen, hbr⟩ := hvalid
  unfold decodeExtProg encodeExtProg
  have hraw := decodeRawExtProgAux_encode prog 0 0 (encodeExtProgAux prog 0 prog).length prog
    (encodeExtProgAux_length_ge prog 0 prog)
  have hlenEq : (encodeExtProgAux prog 0 prog).length = extBytesLen prog :=
    encodeExtProgAux_length prog 0 prog
  rw [hraw, hlenEq]
  exact resolveRawExtEntries_expected prog hlen hbr 0 prog rfl

/-- **Verified 3-byte SSE `xorps` KAT (`encodeExtInst_vZero_xorps_kat`, `[R2-P0-1]`):**
    `vZero` emits `0x0F 0x57 /r` (`xorps %xmm{dst}, %xmm{dst}`, 3 bytes, matching `llvm-mc 21.1.8`)
    instead of legacy MMX `0x0F 0xEF` (`pxor %mm, %mm`). -/
theorem encodeExtInst_vZero_xorps_kat :
    encodeExtInst (.vZero .v0) = [0x0F, 0x57, 0xC0] ∧
    encodeExtInst (.vZero .v1) = [0x0F, 0x57, 0xC9] ∧
    encodeExtInst (.vZero .v2) = [0x0F, 0x57, 0xD2] ∧
    encodeExtInst (.vZero .v3) = [0x0F, 0x57, 0xDB] ∧
    decodeExtInst [0x0F, 0xEF, 0xC0] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Verified RIP-Relative `condBranch` KAT (`encodeExtProg_condBranch_rel32_kat`, `[R2-P0-3]`):**
    For `[cmpRR .rax .rdi (3 B), condBranch .eq 3 (6 B), addImm .rax 1#32 (7 B), ret (1 B)]`,
    `condBranch .eq 3` jumps over the 7-byte `addImm` instruction, so `encodeExtProg` emits
    `0x0F 0x84 0x07 0x00 0x00 0x00` (`je +7`, verified via `llvm-mc 21.1.8`) rather than raw
    instruction index `3`, and `decodeExtProg` recovers the exact program! -/
theorem encodeExtProg_condBranch_rel32_kat :
    let prog : List ExtRewriteInst :=
      [.cmpRR .rax .rdi, .condBranch .eq 3, .addImm .rax 1#32, .ret]
    encodeExtProg prog =
      [0x48, 0x39, 0xF8,
       0x0F, 0x84, 0x07, 0x00, 0x00, 0x00,
       0x48, 0x81, 0xC0, 0x01, 0x00, 0x00, 0x00,
       0xC3] ∧
    decodeExtProg (encodeExtProg prog) = some prog :=
  ⟨rfl, rfl⟩

/-- **Fail-Closed Mid-Instruction Branch Negative Control (`neg_ext_mid_insn_branch_target_rejected`, `[R2-P0-3]`):**
    A `je +3` landing in the middle of the 7-byte `addImm .rax 1#32` instruction (offset `9 + 3 = 12`,
    which is NOT an instruction boundary `{0, 3, 9, 16, 17}`) is strictly rejected (`none`) by `decodeExtProg`! -/
theorem neg_ext_mid_insn_branch_target_rejected :
    decodeExtProg
      [0x48, 0x39, 0xF8,
       0x0F, 0x84, 0x03, 0x00, 0x00, 0x00,
       0x48, 0x81, 0xC0, 0x01, 0x00, 0x00, 0x00,
       0xC3] = none :=
  rfl

/-- **Fail-Closed Negative Control (`neg_ext_truncated_5byte_evex_rejected`, `[P1-27c]`):**
    Proves that 5-byte truncated EVEX prefixes (`[0x62, 0xF1, 0x7D, 0x08, 0x72]` for `VPROLD`
    and `[0x62, 0xF1, 0xFD, 0x08, 0x72]` for `VPROLQ`, missing ModRM + imm8) strictly decode
    to `none`, whereas valid 7-byte EVEX encodings (`length = 7`) decode back to the exact
    `vRol32x4` / `vRol64x2` instructions! -/
theorem neg_ext_truncated_5byte_evex_rejected :
    decodeExtInst [0x62, 0xF1, 0x7D, 0x08, 0x72] = none ∧
    decodeExtInst [0x62, 0xF1, 0xFD, 0x08, 0x72] = none ∧
    decodeExtProg [0x62, 0xF1, 0x7D, 0x08, 0x72] = none ∧
    decodeExtProg [0x62, 0xF1, 0xFD, 0x08, 0x72] = none ∧
    (encodeExtInst (.vRol32x4 .v0 7)).length = 7 ∧
    (encodeExtInst (.vRol64x2 .v3 13)).length = 7 ∧
    decodeExtInst (encodeExtInst (.vRol32x4 .v0 7)) = some (.vRol32x4 .v0 7, []) ∧
    decodeExtInst (encodeExtInst (.vRol64x2 .v3 13)) = some (.vRol64x2 .v3 13, []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    SECTION 10: Executable Wave 52 Rewrite Passes (`applyW52X86Pass`, `applyW52A64Pass`,
                Unified `applyExtRewritePass`) & Full 50-Rule Coverage (`[R2-P2-8]`)
    ============================================================================ -/

/-- Exact power-of-two shift exponent lookup (`imm = 1#64 <<< k` for `k < 64`). -/
def w52Pow2ShiftAux : Nat → W → Option UInt8
  | 0, _ => none
  | k + 1, imm =>
    if imm == (1#64 <<< k) then some (UInt8.ofNat k)
    else w52Pow2ShiftAux k imm

def w52Pow2Shift (imm : W) : Option UInt8 :=
  w52Pow2ShiftAux 64 imm

private theorem w52Pow2ShiftAux_sound :
    ∀ (n : Nat) (imm : W) (k : UInt8),
      n ≤ 64 →
      w52Pow2ShiftAux n imm = some k →
      k.toNat < 64 ∧ imm = (1#64 <<< k.toNat)
  | 0, _, _, _, h => by simp [w52Pow2ShiftAux] at h
  | n + 1, imm, k, hn, h => by
    simp only [w52Pow2ShiftAux] at h
    split at h
    · rename_i heq
      cases h
      have hlt : n < 64 := by omega
      have htoNat : (UInt8.ofNat n).toNat = n := by
        change n % 256 = n
        exact Nat.mod_eq_of_lt (by omega)
      rw [htoNat]
      exact ⟨hlt, eq_of_beq heq⟩
    · exact w52Pow2ShiftAux_sound n imm k (by omega) h

/-- Total encoded byte length of a `List W52X86Inst` window. -/
def w52X86ProgBytes : List W52X86Inst → Nat
  | [] => 0
  | ins :: rest => w52X86ByteLen ins + w52X86ProgBytes rest

/-- Whether a `W52X86Inst` is a relative branch (`jcc`/`jmp`) whose step reads `s.pc`. -/
def w52X86IsBranch : W52X86Inst → Bool
  | .jccRel32 _ _ | .jccRel8 _ _ | .jmpRel32 _ | .jmpRel8 _ => true
  | _ => false

/-- Architectural state equivalence on `(regs, mem, flags)` for straight-line `W52X86Inst` windows. -/
def W52X86StateEq (s1 s2 : W52X86State) : Prop :=
  s1.regs = s2.regs ∧ s1.mem = s2.mem ∧ s1.flags = s2.flags

private theorem w52X86Step_nonBranch_congr (ins : W52X86Inst) (s1 s2 : W52X86State)
    (heq : W52X86StateEq s1 s2) :
    W52X86StateEq (w52X86Step ins s1) (w52X86Step ins s2) := by
  obtain ⟨hr, hm, hf⟩ := heq
  cases ins <;> simp only [W52X86StateEq, w52X86Step, hr, hm, hf] <;>
    (try split) <;> simp

private theorem w52X86Exec_congr (prog : List W52X86Inst) (s1 s2 : W52X86State)
    (heq : W52X86StateEq s1 s2) :
    W52X86StateEq (w52X86Exec prog s1) (w52X86Exec prog s2) := by
  induction prog generalizing s1 s2 with
  | nil => exact heq
  | cons ins rest ih =>
    exact ih (w52X86Step ins s1) (w52X86Step ins s2) (w52X86Step_nonBranch_congr ins s1 s2 heq)

private theorem w52X86Exec_append (p q : List W52X86Inst) (s : W52X86State) :
    w52X86Exec (p ++ q) s = w52X86Exec q (w52X86Exec p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons ins rest ih => exact ih (w52X86Step ins s)

/-- Executable pattern matcher for ALL 12 Wave 52 x86-64 rules (`201..212`, `[R2-P2-8]`).
    Returns `some (consumedCount, replacement)` with strict byte reduction and exact
    `(regs, mem, flags)` preservation (plus exact taken-target PC preservation for Rule 208). -/
def matchW52X86Rule (ruleId : Nat) (win : List W52X86Inst) : Option (Nat × List W52X86Inst) :=
  match ruleId, win with
  | 201, .storeSpill off src :: .loadSpill src' off' :: _ =>
    if src == src' && off == off' then some (2, [.storeSpill off src]) else none
  | 202, .storeSpill off src :: .loadSpill dst off' :: _ =>
    if off == off' then some (2, [.storeSpill off src, .movRR dst src]) else none
  | 203, .movRR a b :: .movRR c d :: _ =>
    if (c == b && d == a) || (c == a && d == b) then some (2, [.movRR a b]) else none
  | 204, .movImm64 dst _ :: .movImm64 dst' imm :: _ =>
    if dst == dst' then some (2, [.movImm64 dst' imm]) else none
  | 204, .movRR dst _ :: .movImm64 dst' imm :: _ =>
    if dst == dst' then some (2, [.movImm64 dst' imm]) else none
  | 205, .movImm64 dst imm :: _ =>
    if imm.toNat < 2 ^ 32 then some (1, [.movImm32Z dst (imm.setWidth 32)]) else none
  | 205, .movImm32S dst imm32 :: _ =>
    if !imm32.msb then some (1, [.movImm32Z dst imm32]) else none
  | 206, .aluRI32 op dst imm32 :: _ =>
    if imm32 == BitVec.signExtend 32 (imm32.setWidth 8) then
      some (1, [.aluRI8 op dst (imm32.setWidth 8)])
    else none
  | 207, .aluRR op dst src :: .testSelf dst' :: _ =>
    if dst == dst' && (op == .band || op == .bor || op == .bxor) then
      some (2, [.aluRR op dst src])
    else none
  | 208, .jccRel32 cc rel32 :: _ =>
    let rel8 := (rel32 + 4#32).setWidth 8
    if rel32.toInt + 4 == rel8.toInt then some (1, [.jccRel8 cc rel8]) else none
  | 208, .jmpRel32 rel32 :: _ =>
    let rel8 := (rel32 + 3#32).setWidth 8
    if rel32.toInt + 3 == rel8.toInt then some (1, [.jmpRel8 rel8]) else none
  | 209, .jmpRel32 0#32 :: _ => some (1, [])
  | 209, .jmpRel8 0#8 :: _ => some (1, [])
  | 210, .movImm64 tmp imm :: .imulRR dst tmp' :: .movImm64 tmp2 newImm :: _ =>
    if tmp == tmp' && tmp == tmp2 && tmp != dst then
      match w52Pow2Shift imm with
      | some k => some (3, [.shlImm8 dst k, .movImm64 tmp2 newImm])
      | none => none
    else none
  | 211, .loadSpill d1 off :: .loadSpill d2 off' :: _ =>
    if d1 != .rbp && off == off' then
      if d1 == d2 then some (2, [.loadSpill d1 off])
      else some (2, [.loadSpill d1 off, .movRR d2 d1])
    else none
  | 212, .storeSpill off src1 :: .storeSpill off' src2 :: _ =>
    if off == off' then some (2, [.storeSpill off src2]) else none
  | _, _ => none

/-- Single-step executable Wave 52 x86-64 rewrite application. -/
def applyW52X86Step (prog : List W52X86Inst) (step : RewriteTraceStep) : Option (List W52X86Inst) :=
  match matchW52X86Rule step.ruleId (prog.drop step.offset) with
  | some (oldLen, repl) =>
    if step.offset + oldLen ≤ prog.length then
      some (prog.take step.offset ++ repl ++ prog.drop (step.offset + oldLen))
    else none
  | none => none

/-- Executable Wave 52 x86-64 trace replay pass (`[R2-P2-8]`). -/
def applyW52X86Pass (prog : List W52X86Inst) : RewriteTrace → Option (List W52X86Inst)
  | [] => some prog
  | step :: rest =>
    match applyW52X86Step prog step with
    | some prog' => applyW52X86Pass prog' rest
    | none => none

private theorem matchW52X86Rule_sound (ruleId : Nat) (win : List W52X86Inst)
    (oldLen : Nat) (repl : List W52X86Inst)
    (hm : matchW52X86Rule ruleId win = some (oldLen, repl)) :
    oldLen ≤ win.length ∧
    w52X86ProgBytes repl < w52X86ProgBytes (win.take oldLen) ∧
    (∀ s : W52X86State, W52X86StateEq (w52X86Exec (win.take oldLen) s) (w52X86Exec repl s)) := by
  unfold matchW52X86Rule at hm
  split at hm
  · -- 201
    split at hm
    · rename_i off src src' off' _ hcond
      cases hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      have h := rule201_x86_store_reload_same_elim s off src
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · cases hm
  · -- 202
    split at hm
    · rename_i off src dst off' _ hcond
      cases hm
      have hoff : off = off' := eq_of_beq hcond
      subst hoff
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      have h := rule202_x86_store_reload_forward_mov s off dst src
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · cases hm
  · -- 203
    split at hm
    · rename_i a b c d _ hcond
      cases hm
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        have h := (rule203_x86_mov_ping_pong_elim s a b).1
        exact ⟨h.1, h.2.1, h.2.2⟩
      · rw [h1, h2]
        have h := (rule203_x86_mov_ping_pong_elim s a b).2.1
        exact ⟨h.1, h.2.1, h.2.2⟩
    · cases hm
  · -- 204a
    split at hm
    · rename_i dst v1 dst' imm _ hcond
      cases hm
      have hd : dst = dst' := eq_of_beq hcond
      subst hd
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      have h := rule204_x86_dead_def_elim s dst v1 imm none none (Or.inl rfl)
      simpa [W52X86StateEq, w52X86Exec, w52X86Step] using h
    · cases hm
  · -- 204b
    split at hm
    · rename_i dst src dst' imm _ hcond
      cases hm
      have hd : dst = dst' := eq_of_beq hcond
      subst hd
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      have h := rule204_x86_dead_def_elim s dst (s.regs src) imm none none (Or.inl rfl)
      simpa [W52X86StateEq, w52X86Exec, w52X86Step] using h
    · cases hm
  · -- 205a
    split at hm
    · rename_i dst imm _ hlt
      cases hm
      refine ⟨by simp, ?_, fun s => ?_⟩
      · cases hd : dst.isExt <;> simp [w52X86ProgBytes, w52X86ByteLen, hd]
      · have h := (rule205_x86_mov_imm_compact s dst).1 imm hlt
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    · cases hm
  · -- 205b
    split at hm
    · rename_i dst imm32 _ hnn
      cases hm
      have hmsb : imm32.msb = false := by revert hnn; cases imm32.msb <;> simp
      refine ⟨by simp, ?_, fun s => ?_⟩
      · cases hd : dst.isExt <;> simp [w52X86ProgBytes, w52X86ByteLen, hd]
      · have h := (rule205_x86_mov_imm_compact s dst).2.2 imm32 hmsb
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    · cases hm
  · -- 206
    split at hm
    · rename_i op dst imm32 _ hsext
      cases hm
      have heq : imm32 = BitVec.signExtend 32 (imm32.setWidth 8) := eq_of_beq hsext
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      have h := (rule206_x86_alu_imm_compact_and_fold s dst).1 op (imm32.setWidth 8)
      rw [← heq] at h
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · cases hm
  · -- 207
    split at hm
    · rename_i op dst src dst' _ hcond
      cases hm
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hop⟩
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      have hop' : op = .band ∨ op = .bor ∨ op = .bxor := by
        rcases hop with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have h := (rule207_x86_redundant_test_elim s dst src).1 op hop'
      exact ⟨h.1, h.2.1, h.2.2⟩
    · cases hm
  · -- 208a
    dsimp only at hm
    split at hm
    · rename_i cc rel32 _ hcond
      cases hm
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      simp only [W52X86StateEq, List.take_succ_cons, List.take_zero, w52X86Exec, w52X86Step]
      split <;> exact ⟨rfl, rfl, rfl⟩
    · cases hm
  · -- 208b
    dsimp only at hm
    split at hm
    · rename_i rel32 _ hcond
      cases hm
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      simp [W52X86StateEq, w52X86Exec, w52X86Step]
    · cases hm
  · -- 209a
    cases hm
    refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
    have h := (rule209_x86_jump_to_next_elim s).1
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · -- 209b
    cases hm
    refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
    have h := (rule209_x86_jump_to_next_elim s).2
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · -- 210
    split at hm
    · rename_i tmp imm dst tmp' tmp2 newImm _ hcond
      cases hsh : w52Pow2Shift imm with
      | none => simp [hsh] at hm
      | some k =>
        simp only [hsh, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        rcases hcond with ⟨⟨rfl, rfl⟩, hne⟩
        obtain ⟨hk, himm⟩ := w52Pow2ShiftAux_sound 64 imm k (Nat.le_refl 64) hsh
        subst himm
        refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
        have h := rule210_x86_imul_pow2_shift s dst tmp k hne hk
        refine ⟨?_, h.2.1, rfl⟩
        funext r
        change (w52X86Step (.movImm64 tmp newImm)
            (w52X86Exec [.movImm64 tmp (1#64 <<< k.toNat), .imulRR dst tmp] s)).regs r =
          (w52X86Step (.movImm64 tmp newImm) (w52X86Exec [.shlImm8 dst k] s)).regs r
        simp only [w52X86Step]
        by_cases hrt : r = tmp
        · subst hrt; simp [updateReg_eq]
        · rw [updateReg_ne _ _ hrt, updateReg_ne _ _ hrt]
          exact h.1 r hrt
    · cases hm
  · -- 211
    split at hm
    · rename_i d1 off d2 off' _ hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨hbp, rfl⟩
      split at hm
      · rename_i hsame
        cases hm
        have hd : d1 = d2 := eq_of_beq hsame
        subst hd
        refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
        have h := (rule211_x86_redundant_load_spill_elim s off d1 d1 hbp).1
        exact ⟨h.1, h.2.1, h.2.2⟩
      · cases hm
        refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
        have h := (rule211_x86_redundant_load_spill_elim s off d1 d2 hbp).2.1
        exact ⟨h.1, h.2.1, h.2.2⟩
    · cases hm
  · -- 212
    split at hm
    · rename_i off src1 off' src2 _ hcond
      cases hm
      have hoff : off = off' := eq_of_beq hcond
      subst hoff
      refine ⟨by simp, by simp [w52X86ProgBytes, w52X86ByteLen], fun s => ?_⟩
      have h := rule212_x86_dead_spill_store_elim s off src1 src2
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · cases hm
  · cases hm

private theorem w52X86ProgBytes_append (p q : List W52X86Inst) :
    w52X86ProgBytes (p ++ q) = w52X86ProgBytes p + w52X86ProgBytes q := by
  induction p with
  | nil => simp [w52X86ProgBytes]
  | cons x xs ih => simp [w52X86ProgBytes, ih, Nat.add_assoc]

private theorem list_split_window {α : Type} (xs : List α) (off len : Nat) :
    xs = xs.take off ++ (xs.drop off).take len ++ xs.drop (off + len) := by
  have h1 := (List.take_append_drop off xs).symm
  have h2 := (List.take_append_drop len (xs.drop off)).symm
  rw [List.drop_drop] at h2
  rw [List.append_assoc, ← h2]
  exact h1

/-- **Soundness of Executable Wave 52 x86-64 Pass (`applyW52X86Pass_sound`, `[R2-P2-8]`):**
    Every accepted Wave 52 x86-64 rewrite trace (`201..212`) strictly decreases total encoded
    byte length (when non-empty) and preserves exact `(regs, mem, flags)` for EVERY initial
    arbitrary state `s : W52X86State`! -/
theorem applyW52X86Pass_sound (prog prog' : List W52X86Inst) (tr : RewriteTrace)
    (hpass : applyW52X86Pass prog tr = some prog') :
    w52X86ProgBytes prog' ≤ w52X86ProgBytes prog ∧
    (tr ≠ [] → w52X86ProgBytes prog' < w52X86ProgBytes prog) ∧
    (∀ s : W52X86State, W52X86StateEq (w52X86Exec prog s) (w52X86Exec prog' s)) := by
  induction tr generalizing prog with
  | nil =>
    simp [applyW52X86Pass] at hpass
    subst hpass
    exact ⟨Nat.le_refl _, fun h => absurd rfl h, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | cons step rest ih =>
    simp only [applyW52X86Pass] at hpass
    cases hst : applyW52X86Step prog step with
    | none => simp [hst] at hpass
    | some mid =>
      simp only [hst] at hpass
      unfold applyW52X86Step at hst
      cases hm : matchW52X86Rule step.ruleId (prog.drop step.offset) with
      | none => simp [hm] at hst
      | some p =>
        rcases p with ⟨oldLen, repl⟩
        simp only [hm] at hst
        split at hst
        · rename_i hbounds
          cases hst
          obtain ⟨_, hbytes, heqWin⟩ := matchW52X86Rule_sound step.ruleId _ oldLen repl hm
          obtain ⟨hleRest, _, heqRest⟩ := ih _ hpass
          have hsplit := list_split_window prog step.offset oldLen
          have hStepBytes :
              w52X86ProgBytes (prog.take step.offset ++ repl ++ prog.drop (step.offset + oldLen)) <
              w52X86ProgBytes prog := by
            have hProgBytes : w52X86ProgBytes prog =
                w52X86ProgBytes (prog.take step.offset) +
                w52X86ProgBytes ((prog.drop step.offset).take oldLen) +
                w52X86ProgBytes (prog.drop (step.offset + oldLen)) := by
              conv => lhs; rw [hsplit]
              simp only [w52X86ProgBytes_append]
            rw [hProgBytes]
            simp only [w52X86ProgBytes_append]
            omega
          refine ⟨by omega, fun _ => by omega, fun s => ?_⟩
          have h1 : W52X86StateEq (w52X86Exec prog s)
              (w52X86Exec (prog.take step.offset ++ repl ++ prog.drop (step.offset + oldLen)) s) := by
            have hExecSplit : w52X86Exec prog s =
                w52X86Exec (prog.drop (step.offset + oldLen))
                  (w52X86Exec ((prog.drop step.offset).take oldLen) (w52X86Exec (prog.take step.offset) s)) := by
              conv => lhs; rw [hsplit]
              simp only [w52X86Exec_append]
            rw [hExecSplit]
            simp only [w52X86Exec_append]
            exact w52X86Exec_congr _ _ _ (heqWin (w52X86Exec (prog.take step.offset) s))
          have h2 := heqRest s
          exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
        · simp at hst

/-- Architectural state equivalence on `(regs, sp, mem, nzcv)` for `W52A64Inst` windows. -/
def W52A64StateEq (s1 s2 : W52A64State) : Prop :=
  s1.regs = s2.regs ∧ s1.sp = s2.sp ∧ s1.mem = s2.mem ∧ s1.nzcv = s2.nzcv

private theorem w52A64Step_congr (ins : W52A64Inst) (s1 s2 : W52A64State)
    (heq : W52A64StateEq s1 s2) :
    W52A64StateEq (w52A64Step ins s1) (w52A64Step ins s2) := by
  obtain ⟨hr, hsp, hm, hnz⟩ := heq
  cases ins <;> simp [W52A64StateEq, w52A64Step, hr, hsp, hm, hnz]

private theorem w52A64Exec_congr (prog : List W52A64Inst) (s1 s2 : W52A64State)
    (heq : W52A64StateEq s1 s2) :
    W52A64StateEq (w52A64Exec prog s1) (w52A64Exec prog s2) := by
  induction prog generalizing s1 s2 with
  | nil => exact heq
  | cons ins rest ih =>
    exact ih (w52A64Step ins s1) (w52A64Step ins s2) (w52A64Step_congr ins s1 s2 heq)

private theorem w52A64Exec_append (p q : List W52A64Inst) (s : W52A64State) :
    w52A64Exec (p ++ q) s = w52A64Exec q (w52A64Exec p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons ins rest ih => exact ih (w52A64Step ins s)

/-- Executable pattern matcher for ALL 9 Wave 52 AArch64 rules (`220..228`, `[R2-P2-8]`).
    Returns `some (consumedCount, replacement)` with strict instruction/byte reduction (`4 B/insn`)
    and exact `(regs, sp, mem, nzcv)` preservation! -/
def matchW52A64Rule (ruleId : Nat) (win : List W52A64Inst) : Option (Nat × List W52A64Inst) :=
  match ruleId, win with
  | 220, .branchRel4 4 :: _ => some (1, [])
  | 221, .strU64 r1 off :: .ldrU64 r1' off' :: _ =>
    if r1 == r1' && off == off' then some (2, [.strU64 r1 off]) else none
  | 222, .strU64 r1 off :: .ldrU64 r2 off' :: .aluUse dst lhs rhs op :: _ =>
    if off == off' && dst == r2 then
      some (3, [.strU64 r1 off, w52A64SubstAlu dst lhs rhs r2 r1 op])
    else none
  | 223, .movRR rd _ :: .movz rd' imm16 hw :: _ =>
    if rd == rd' then some (2, [.movz rd' imm16 hw]) else none
  | 224, .strU64 _ off :: .strU64 r2 off' :: _ =>
    if off == off' then some (2, [.strU64 r2 off]) else none
  | 225, .movRR a b :: .movRR c d :: _ =>
    if (c == b && d == a) || (c == a && d == b) then some (2, [.movRR a b]) else none
  | 226, .movz rd imm16 hw1 :: .movk rd' 0#16 hw2 :: _ =>
    if rd == rd' && hw1 != hw2 then some (2, [.movz rd imm16 hw1]) else none
  | 227, .ldrU64 r off :: .ldrU64 r' off' :: _ =>
    if r == r' && off == off' then some (2, [.ldrU64 r off]) else none
  | 228, .movRR dst src :: .aluUse useDst lhs rhs op :: _ =>
    if useDst == dst then some (2, [w52A64SubstAlu useDst lhs rhs dst src op]) else none
  | _, _ => none

/-- Single-step executable Wave 52 AArch64 rewrite application. -/
def applyW52A64Step (prog : List W52A64Inst) (step : RewriteTraceStep) : Option (List W52A64Inst) :=
  match matchW52A64Rule step.ruleId (prog.drop step.offset) with
  | some (oldLen, repl) =>
    if step.offset + oldLen ≤ prog.length then
      some (prog.take step.offset ++ repl ++ prog.drop (step.offset + oldLen))
    else none
  | none => none

/-- Executable Wave 52 AArch64 trace replay pass (`[R2-P2-8]`). -/
def applyW52A64Pass (prog : List W52A64Inst) : RewriteTrace → Option (List W52A64Inst)
  | [] => some prog
  | step :: rest =>
    match applyW52A64Step prog step with
    | some prog' => applyW52A64Pass prog' rest
    | none => none

private theorem matchW52A64Rule_sound (ruleId : Nat) (win : List W52A64Inst)
    (oldLen : Nat) (repl : List W52A64Inst)
    (hm : matchW52A64Rule ruleId win = some (oldLen, repl)) :
    oldLen ≤ win.length ∧
    repl.length < (win.take oldLen).length ∧
    (∀ s : W52A64State, W52A64StateEq (w52A64Exec (win.take oldLen) s) (w52A64Exec repl s)) := by
  unfold matchW52A64Rule at hm
  split at hm
  · -- 220
    cases hm
    refine ⟨by simp, by simp, fun s => ?_⟩
    have h := rule220_a64_branch_to_next_elim s
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · -- 221
    split at hm
    · rename_i r1 off r1' off' _ hcond
      cases hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      refine ⟨by simp, by simp, fun s => rule221_a64_str_ldr_same_elim s r1 off⟩
    · cases hm
  · -- 222
    split at hm
    · rename_i r1 off r2 off' dst lhs rhs op _ hcond
      cases hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      refine ⟨by simp, by simp, fun s => ?_⟩
      have h := (rule222_a64_str_ldr_forward_use_elim s r1 dst dst lhs rhs off op).1
      exact ⟨funext fun r => h.1 r (Or.inr rfl), h.2.1, h.2.2.1, h.2.2.2⟩
    · cases hm
  · -- 223
    split at hm
    · rename_i rd src rd' imm16 hw _ hcond
      cases hm
      have hd : rd = rd' := eq_of_beq hcond
      subst hd
      refine ⟨by simp, by simp, fun s => ?_⟩
      have h := rule223_a64_dead_def_elim s rd (s.regs src) (w52A64MovzVal imm16 hw) none none (Or.inl rfl)
      simpa [W52A64StateEq, w52A64Exec, w52A64Step] using h
    · cases hm
  · -- 224
    split at hm
    · rename_i r1 off r2 off' _ hcond
      cases hm
      have hoff : off = off' := eq_of_beq hcond
      subst hoff
      refine ⟨by simp, by simp, fun s => ?_⟩
      have h := rule224_a64_dead_stack_store_elim s r1 r2 off id
        (fun st1 st2 hr hsp hnz hmem => ⟨hr, rfl, rfl, hnz, hmem⟩)
      simpa [W52A64StateEq, w52A64Exec, w52A64Step] using h
    · cases hm
  · -- 225
    split at hm
    · rename_i a b c d _ hcond
      cases hm
      refine ⟨by simp, by simp, fun s => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact (rule225_a64_mov_ping_pong_elim s a b).1
      · rw [h1, h2]
        exact (rule225_a64_mov_ping_pong_elim s a b).2
    · cases hm
  · -- 226
    split at hm
    · rename_i rd imm16 hw1 rd' hw2 _ hcond
      cases hm
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨rfl, hne⟩
      refine ⟨by simp, by simp, fun s => rule226_a64_movz_movk_zero_elim s rd imm16 hw1 hw2 hne⟩
    · cases hm
  · -- 227
    split at hm
    · rename_i r off r' off' _ hcond
      cases hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      refine ⟨by simp, by simp, fun s => rule227_a64_redundant_ldr_elim s r off⟩
    · cases hm
  · -- 228
    split at hm
    · rename_i dst src useDst lhs rhs op _ hcond
      cases hm
      have hd : useDst = dst := eq_of_beq hcond
      subst hd
      refine ⟨by simp, by simp, fun s => ?_⟩
      have h := rule228_a64_mov_reg_forward_use_elim s useDst src useDst lhs rhs op
      exact ⟨funext fun r => h.1 r (Or.inr rfl), h.2.1, h.2.2.1, h.2.2.2⟩
    · cases hm
  · cases hm

/-- **Soundness of Executable Wave 52 AArch64 Pass (`applyW52A64Pass_sound`, `[R2-P2-8]`):**
    Every accepted Wave 52 AArch64 rewrite trace (`220..228`) strictly decreases instruction count
    (and encoded bytes at 4 B/insn) when non-empty, and preserves exact `(regs, sp, mem, nzcv)`
    for EVERY initial arbitrary state `s : W52A64State`! -/
theorem applyW52A64Pass_sound (prog prog' : List W52A64Inst) (tr : RewriteTrace)
    (hpass : applyW52A64Pass prog tr = some prog') :
    prog'.length ≤ prog.length ∧
    (tr ≠ [] → prog'.length < prog.length) ∧
    (∀ s : W52A64State, W52A64StateEq (w52A64Exec prog s) (w52A64Exec prog' s)) := by
  induction tr generalizing prog with
  | nil =>
    simp [applyW52A64Pass] at hpass
    subst hpass
    exact ⟨Nat.le_refl _, fun h => absurd rfl h, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | cons step rest ih =>
    simp only [applyW52A64Pass] at hpass
    cases hst : applyW52A64Step prog step with
    | none => simp [hst] at hpass
    | some mid =>
      simp only [hst] at hpass
      unfold applyW52A64Step at hst
      cases hm : matchW52A64Rule step.ruleId (prog.drop step.offset) with
      | none => simp [hm] at hst
      | some p =>
        rcases p with ⟨oldLen, repl⟩
        simp only [hm] at hst
        split at hst
        · rename_i hbounds
          cases hst
          obtain ⟨_, hlen, heqWin⟩ := matchW52A64Rule_sound step.ruleId _ oldLen repl hm
          obtain ⟨hleRest, _, heqRest⟩ := ih _ hpass
          have hsplit := list_split_window prog step.offset oldLen
          have hStepLen :
              (prog.take step.offset ++ repl ++ prog.drop (step.offset + oldLen)).length < prog.length := by
            have hProgLen : prog.length =
                (prog.take step.offset).length +
                ((prog.drop step.offset).take oldLen).length +
                (prog.drop (step.offset + oldLen)).length := by
              conv => lhs; rw [hsplit]
              simp only [List.length_append]
            rw [hProgLen]
            simp only [List.length_append]
            omega
          refine ⟨by omega, fun _ => by omega, fun s => ?_⟩
          have h1 : W52A64StateEq (w52A64Exec prog s)
              (w52A64Exec (prog.take step.offset ++ repl ++ prog.drop (step.offset + oldLen)) s) := by
            have hExecSplit : w52A64Exec prog s =
                w52A64Exec (prog.drop (step.offset + oldLen))
                  (w52A64Exec ((prog.drop step.offset).take oldLen) (w52A64Exec (prog.take step.offset) s)) := by
              conv => lhs; rw [hsplit]
              simp only [w52A64Exec_append]
            rw [hExecSplit]
            simp only [w52A64Exec_append]
            exact w52A64Exec_congr _ _ _ (heqWin (w52A64Exec (prog.take step.offset) s))
          have h2 := heqRest s
          exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
        · simp at hst

/-- Unified rewrite-pass target across all 4 certified rule domains covering all 50 rules:
    - `.base` (rules `1..5` via `NobleRewriteTrace.checkRewriteTrace` / `applyRewriteTrace`)
    - `.ext` (rules `101..124` via `checkExtRewriteTrace` / `applyExtRewriteTrace`)
    - `.w52x86` (rules `201..212` via `applyW52X86Pass`)
    - `.w52a64` (rules `220..228` via `applyW52A64Pass`). -/
inductive ExtRewritePassTarget where
  | base   (prog : List NobleRewriteTrace.RewriteInst)
  | ext    (prog : List ExtRewriteInst)
  | w52x86 (prog : List W52X86Inst)
  | w52a64 (prog : List W52A64Inst)
  deriving DecidableEq, Repr

/-- Unified executable rewrite pass across all 50 certified rules (`[R2-P2-8]`). -/
def applyExtRewritePass (target : ExtRewritePassTarget) (tr : RewriteTrace) :
    Option ExtRewritePassTarget :=
  match target with
  | .base prog =>
    if NobleRewriteTrace.checkRewriteTrace prog tr then
      some (.base (NobleRewriteTrace.applyRewriteTrace prog tr))
    else none
  | .ext prog =>
    if checkExtRewriteTrace prog tr then some (.ext (applyExtRewriteTrace prog tr)) else none
  | .w52x86 prog => (applyW52X86Pass prog tr).map .w52x86
  | .w52a64 prog => (applyW52A64Pass prog tr).map .w52a64

/-- All 21 Wave 52 certified rule IDs (`201..212` x86-64 + `220..228` AArch64). -/
def w52CertifiedRuleIds : List Nat :=
  [201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212,
   220, 221, 222, 223, 224, 225, 226, 227, 228]

/-- All 50 certified rule IDs across `.base` (5) + `.ext` (24) + `.w52x86` (12) + `.w52a64` (9). -/
def all50CertifiedRuleIds : List Nat :=
  [1, 2, 3, 4, 5] ++
  [101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
   113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] ++
  w52CertifiedRuleIds

private def w52X86WitnessProg : Nat → List W52X86Inst
  | 201 => [.storeSpill 8#64 .rax, .loadSpill .rax 8#64]
  | 202 => [.storeSpill 8#64 .rax, .loadSpill .rcx 8#64]
  | 203 => [.movRR .rax .rcx, .movRR .rcx .rax]
  | 204 => [.movImm64 .rax 1#64, .movImm64 .rax 2#64]
  | 205 => [.movImm64 .rax 7#64]
  | 206 => [.aluRI32 .add .rax 5#32]
  | 207 => [.aluRR .band .rax .rcx, .testSelf .rax]
  | 208 => [.jmpRel32 10#32]
  | 209 => [.jmpRel32 0#32]
  | 210 => [.movImm64 .rcx 8#64, .imulRR .rax .rcx, .movImm64 .rcx 0#64]
  | 211 => [.loadSpill .rax 8#64, .loadSpill .rax 8#64]
  | 212 => [.storeSpill 8#64 .rax, .storeSpill 8#64 .rcx]
  | _   => []

private def w52A64WitnessProg : Nat → List W52A64Inst
  | 220 => [.branchRel4 4]
  | 221 => [.strU64 ⟨0, by decide⟩ 8#64, .ldrU64 ⟨0, by decide⟩ 8#64]
  | 222 => [.strU64 ⟨0, by decide⟩ 8#64, .ldrU64 ⟨1, by decide⟩ 8#64,
            .aluUse ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ .add]
  | 223 => [.movRR ⟨0, by decide⟩ ⟨1, by decide⟩, .movz ⟨0, by decide⟩ 7#16 ⟨0, by decide⟩]
  | 224 => [.strU64 ⟨0, by decide⟩ 8#64, .strU64 ⟨1, by decide⟩ 8#64]
  | 225 => [.movRR ⟨0, by decide⟩ ⟨1, by decide⟩, .movRR ⟨1, by decide⟩ ⟨0, by decide⟩]
  | 226 => [.movz ⟨0, by decide⟩ 5#16 ⟨0, by decide⟩, .movk ⟨0, by decide⟩ 0#16 ⟨1, by decide⟩]
  | 227 => [.ldrU64 ⟨0, by decide⟩ 8#64, .ldrU64 ⟨0, by decide⟩ 8#64]
  | 228 => [.movRR ⟨0, by decide⟩ ⟨1, by decide⟩,
            .aluUse ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ .add]
  | _   => []

/-- **Full 21-Rule Wave 52 Executable Pass Wiring Witness (`all_w52_21_rules_wired_and_firing`, `[R2-P2-8]`):**
    Proves that EVERY ONE of the 21 Wave 52 certified rules (`201..212` x86-64 + `220..228` AArch64)
    is wired into `applyExtRewritePass` (via `applyW52X86Pass` / `applyW52A64Pass`), fires on a concrete
    witness program, and completes the 50-rule certified inventory (`all50CertifiedRuleIds.length = 50`). -/
theorem all_w52_21_rules_wired_and_firing :
    all50CertifiedRuleIds.length = totalCertifiedRewriteRuleCount ∧
    w52CertifiedRuleIds.length = 21 ∧
    ([201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212].all fun rid =>
      (applyExtRewritePass (.w52x86 (w52X86WitnessProg rid)) [{ offset := 0, ruleId := rid }]).isSome) = true ∧
    ([220, 221, 222, 223, 224, 225, 226, 227, 228].all fun rid =>
      (applyExtRewritePass (.w52a64 (w52A64WitnessProg rid)) [{ offset := 0, ruleId := rid }]).isSome) = true :=
  ⟨rfl, rfl, by decide, by decide⟩

end NobleRewriteTraceExt

