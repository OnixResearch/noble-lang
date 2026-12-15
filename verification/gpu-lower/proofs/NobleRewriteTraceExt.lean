import NobleRewriteTraceSem

/-!
# Noble Extended Proof-Carrying Rewrite-Trace Optimizer & Packed-SIMD Rules (`NobleRewriteTraceExt`)

Pure Lean 4.35 formalization (`0 sorryAx`, `0 bv_decide`, `0 native_decide`;
axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) extending
`NobleRewriteTraceSem` (5 base rules) with **24 NEW proved algebraic, bitwise, shift/rotate
fusion, and packed 4×32-bit / 2×64-bit SIMD rewrite rules** (total **29 proved rules** across
`NobleRewriteTraceSem` + `NobleRewriteTraceExt`):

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
  - `rule121_v_rol32x4_fuse`: `[vRol32x4 v c1, vRol32x4 v c2]` -> `[vRol32x4 v ((c1 + c2) % 32)]` (`-5 B`)
  - `rule122_v_rol64x2_fuse`: `[vRol64x2 v c1, vRol64x2 v c2]` -> `[vRol64x2 v ((c1 + c2) % 64)]` (`-5 B`)
  - `rule123_v_and_self_elim`: `[vAndRR v v]` -> `[]` (`-4 B`)
  - `rule124_v_or_self_elim`: `[vOrRR v v]` -> `[]` (`-4 B`)

Reuses all core types from `X86_64RegAllocSem`, `X86_64ScalarSuperoptSem`, `NobleNativeExt`,
and `NobleRewriteTraceSem` (ZERO duplicate core types; passes `lean-core-uniqueness`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace NobleRewriteTraceExt

open X86_64RegAllocSem (Gpr RegFile Mem X86Flags CondCode
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  evalCond flagsOfSub u32ToLeBytes)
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
    [0x0F, 0xEF, (0xC0 : UInt8) ||| (dst.enc <<< 3) ||| dst.enc]
  | .vRol32x4 v imm =>
    [0x62, 0xF1, 0x7D, (0xC8 : UInt8) ||| v.enc, imm]
  | .vRol64x2 v imm =>
    [0x62, 0xF1, 0xFD, (0xC8 : UInt8) ||| v.enc, imm]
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
  | .condBranch cc target => [0x0F, rwCondOpcode cc] ++ u32ToLeBytes (BitVec.ofNat 32 target)
  | .ret => [0xC3]

def encodeExtProg (prog : List ExtRewriteInst) : List UInt8 :=
  prog.flatMap encodeExtInst

def extBytesLen (prog : List ExtRewriteInst) : Nat :=
  (encodeExtProg prog).length

def extByteOffset (prog : List ExtRewriteInst) (pc : Nat) : Nat :=
  extBytesLen (prog.take pc)

private theorem extBytesLen_nil : extBytesLen [] = 0 := rfl

private theorem extBytesLen_cons (ins : ExtRewriteInst) (rest : List ExtRewriteInst) :
    extBytesLen (ins :: rest) = (encodeExtInst ins).length + extBytesLen rest := by
  simp [extBytesLen, encodeExtProg]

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

/-- Rule 120 (Packed SIMD): `[vXorRR v v]` (4 B) -> `[vZero v]` (3 B). -/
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

/-- Rule 121 (Packed 4×32-bit SIMD): `[vRol32x4 v c1, vRol32x4 v c2]` (10 B) ->
    `[vRol32x4 v ((c1 + c2) % 32)]` (5 B). -/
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

/-- Combined certified rule inventory across `NobleRewriteTraceSem` (5) + `NobleRewriteTraceExt` (24). -/
def totalCertifiedRewriteRuleCount : Nat := 5 + 24

theorem totalCertifiedRewriteRuleCount_ge_20 : 20 ≤ totalCertifiedRewriteRuleCount := by decide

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
    .vRol32x4 .v0 16,             -- Rule 121: fuse -> vRol32x4 .v0 28 (-5 B)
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
    extBytesLen extDemoOrigProg = 86 ∧ extBytesLen extDemoOptProg = 37 :=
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

end NobleRewriteTraceExt

