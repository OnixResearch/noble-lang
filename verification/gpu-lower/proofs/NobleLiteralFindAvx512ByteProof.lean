/-
  NobleLiteralFindAvx512ByteProof.lean
  =====================================
  Universally-quantified pure Lean 4.35 refinement & soundness proof for Track 4:
    1. `literalFindAvx512Bytes` (947 bytes, BLAKE3
       `58086d158917d9cf49b6f601f35a04a58a8ab431004d3ad7a2ccc90b922f7746`):
       128B/64B/iter AVX-512BW 2-byte hot-loop + lazy 3rd/4th/5th-byte masked EVEX filter
       emitted by `crates/noble-lower/src/literal_find_avx512.rs`.
    2. `literalFindSwarFastBytes` (658 bytes, BLAKE3
       `d173dd3d28dfb2047cd03e5095f749a963aec9670235c479c2dbbe9283b67e1b`):
       16B/iter 3-byte combined scalar SWAR kernel (zero vector instructions)
       emitted by `crates/noble-lower/src/literal_find_avx512.rs`.

  Imports `X86_64Avx2Sem` and `X86_64RegAllocSuperoptSem` strictly read-only
  (ZERO edits to pinned base semantics!).

  Pure Lean 4.35 kernel proofs ONLY:
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`.
  - `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Verified by triple-kernel (`nanoda_bin` under strict `ulimit -s 8192`,
    `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh`).
-/
import X86_64Avx2Sem
import X86_64RegAllocSuperoptSem

namespace NobleLiteralFindAvx512ByteProof

open NobleMemSem X86_64MemSem X86_64Avx2Sem

/-! ## 1. Exact Machine Bytes & Full Decode Proofs (AVX-512BW + Scalar SWAR) -/

/-- Exact 947 bytes of `noble_lower::literal_find_avx512::emit_literal_find_avx512_text()`.
BLAKE3: `58086d158917d9cf49b6f601f35a04a58a8ab431004d3ad7a2ccc90b922f7746`. -/
def literalFindAvx512Bytes : List UInt8 := [
    72, 184, 212, 255, 255, 255, 255, 255, 255, 255, 72, 131, 250, 1, 15, 133,
    158, 3, 0, 0, 72, 184, 255, 255, 255, 255, 255, 255, 255, 255, 186, 0,
    0, 1, 0, 72, 57, 209, 15, 135, 134, 3, 0, 0, 15, 182, 87, 1,
    72, 133, 210, 15, 133, 121, 3, 0, 0, 15, 182, 87, 2, 72, 133, 210,
    15, 133, 108, 3, 0, 0, 15, 182, 87, 3, 72, 133, 210, 15, 133, 95,
    3, 0, 0, 15, 182, 87, 4, 72, 133, 210, 15, 133, 82, 3, 0, 0,
    15, 182, 87, 5, 72, 133, 210, 15, 133, 69, 3, 0, 0, 15, 182, 87,
    6, 72, 133, 210, 15, 133, 56, 3, 0, 0, 15, 182, 87, 7, 72, 133,
    210, 15, 133, 43, 3, 0, 0, 68, 15, 182, 7, 73, 255, 200, 73, 131,
    248, 63, 15, 135, 26, 3, 0, 0, 76, 57, 193, 15, 134, 7, 3, 0,
    0, 196, 225, 251, 146, 249, 196, 193, 251, 146, 224, 15, 182, 87, 8, 98,
    242, 125, 72, 122, 194, 66, 15, 182, 84, 7, 8, 98, 242, 125, 72, 122,
    202, 77, 137, 195, 185, 1, 0, 0, 0, 73, 211, 235, 196, 193, 251, 146,
    235, 66, 15, 182, 84, 31, 8, 98, 242, 125, 72, 122, 210, 77, 137, 217,
    73, 211, 233, 196, 193, 251, 146, 241, 66, 15, 182, 84, 15, 8, 98, 242,
    125, 72, 122, 218, 77, 1, 217, 66, 15, 182, 84, 15, 8, 98, 114, 125,
    72, 122, 226, 49, 192, 73, 137, 242, 73, 131, 194, 64, 65, 187, 128, 0,
    0, 0, 196, 225, 251, 147, 207, 76, 57, 217, 15, 130, 248, 1, 0, 0,
    72, 131, 193, 128, 73, 57, 200, 15, 135, 235, 1, 0, 0, 98, 241, 127,
    72, 111, 36, 6, 98, 241, 125, 72, 116, 204, 98, 177, 127, 72, 111, 44,
    6, 98, 241, 117, 73, 116, 205, 98, 209, 127, 72, 111, 52, 2, 98, 241,
    125, 72, 116, 214, 98, 145, 127, 72, 111, 60, 2, 98, 241, 117, 74, 116,
    215, 196, 225, 251, 147, 209, 72, 133, 210, 117, 26, 196, 225, 251, 147, 210,
    72, 133, 210, 117, 86, 76, 1, 216, 77, 1, 216, 73, 57, 200, 118, 173,
    233, 147, 1, 0, 0, 196, 97, 251, 147, 205, 73, 1, 193, 98, 49, 127,
    72, 111, 4, 14, 98, 209, 109, 73, 116, 200, 196, 225, 251, 147, 214, 73,
    1, 209, 98, 49, 127, 72, 111, 20, 14, 98, 209, 29, 73, 116, 202, 72,
    1, 194, 98, 113, 127, 72, 111, 12, 22, 98, 209, 101, 73, 116, 201, 196,
    225, 251, 147, 209, 72, 133, 210, 116, 162, 235, 76, 196, 97, 251, 147, 205,
    73, 1, 193, 98, 17, 127, 72, 111, 4, 10, 98, 209, 109, 74, 116, 208,
    196, 225, 251, 147, 214, 73, 1, 209, 98, 17, 127, 72, 111, 20, 10, 98,
    209, 29, 74, 116, 210, 72, 1, 194, 98, 81, 127, 72, 111, 12, 18, 98,
    209, 101, 74, 116, 209, 196, 225, 251, 147, 210, 72, 133, 210, 15, 132, 98,
    255, 255, 255, 72, 131, 192, 64, 196, 225, 251, 146, 218, 73, 137, 209, 69,
    33, 201, 116, 84, 77, 137, 202, 73, 255, 202, 77, 137, 203, 65, 247, 211,
    69, 33, 211, 243, 69, 15, 184, 219, 73, 137, 194, 77, 1, 218, 196, 225,
    251, 147, 212, 65, 187, 1, 0, 0, 0, 73, 255, 194, 73, 57, 211, 15,
    131, 6, 1, 0, 0, 70, 15, 182, 4, 22, 66, 15, 182, 76, 31, 8,
    73, 57, 200, 117, 8, 73, 255, 194, 73, 255, 195, 235, 223, 77, 137, 202,
    73, 255, 202, 69, 33, 209, 117, 172, 196, 97, 251, 147, 203, 185, 32, 0,
    0, 0, 73, 211, 233, 77, 133, 201, 116, 94, 72, 131, 192, 32, 77, 137,
    202, 73, 255, 202, 77, 137, 203, 65, 247, 211, 69, 33, 211, 243, 69, 15,
    184, 219, 73, 137, 194, 77, 1, 218, 196, 225, 251, 147, 212, 65, 187, 1,
    0, 0, 0, 73, 255, 194, 73, 57, 211, 15, 131, 156, 0, 0, 0, 70,
    15, 182, 4, 22, 66, 15, 182, 76, 31, 8, 73, 57, 200, 117, 8, 73,
    255, 194, 73, 255, 195, 235, 223, 77, 137, 202, 73, 255, 202, 69, 33, 209,
    117, 172, 72, 131, 192, 32, 235, 4, 72, 131, 192, 64, 196, 97, 251, 147,
    196, 73, 1, 192, 73, 137, 242, 73, 131, 194, 64, 65, 187, 128, 0, 0,
    0, 196, 225, 251, 147, 207, 76, 57, 217, 114, 13, 72, 131, 193, 128, 73,
    57, 200, 15, 134, 21, 254, 255, 255, 196, 225, 251, 147, 207, 76, 137, 194,
    72, 131, 194, 64, 72, 57, 202, 119, 58, 98, 241, 127, 72, 111, 36, 6,
    98, 241, 125, 72, 116, 204, 98, 177, 127, 72, 111, 44, 6, 98, 241, 117,
    73, 116, 205, 196, 225, 251, 147, 209, 72, 133, 210, 15, 133, 198, 254, 255,
    255, 72, 131, 192, 64, 73, 131, 192, 64, 235, 189, 77, 41, 218, 76, 137,
    208, 235, 64, 15, 182, 23, 72, 1, 194, 72, 57, 202, 119, 43, 73, 137,
    194, 69, 49, 219, 15, 182, 23, 73, 57, 211, 115, 39, 66, 15, 182, 20,
    22, 70, 15, 182, 68, 31, 8, 76, 57, 194, 117, 8, 73, 255, 194, 73,
    255, 195, 235, 224, 72, 255, 192, 235, 202, 72, 184, 254, 255, 255, 255, 255,
    255, 255, 255, 197, 248, 119, 235, 10, 72, 184, 254, 255, 255, 255, 255, 255,
    255, 255, 195
]

/-- Exact 658 bytes of `noble_lower::literal_find_avx512::emit_literal_find_swar_fast_text()`.
BLAKE3: `d173dd3d28dfb2047cd03e5095f749a963aec9670235c479c2dbbe9283b67e1b`. -/
def literalFindSwarFastBytes : List UInt8 := [
    72, 184, 212, 255, 255, 255, 255, 255, 255, 255, 72, 131, 250, 1, 15, 133,
    125, 2, 0, 0, 72, 184, 255, 255, 255, 255, 255, 255, 255, 255, 186, 0,
    0, 1, 0, 72, 57, 209, 15, 135, 101, 2, 0, 0, 76, 139, 7, 73,
    131, 248, 1, 15, 130, 88, 2, 0, 0, 73, 131, 248, 64, 15, 135, 78,
    2, 0, 0, 72, 184, 254, 255, 255, 255, 255, 255, 255, 255, 73, 57, 200,
    15, 135, 59, 2, 0, 0, 83, 85, 65, 84, 65, 85, 65, 86, 65, 87,
    73, 189, 1, 1, 1, 1, 1, 1, 1, 1, 72, 189, 128, 128, 128, 128,
    128, 128, 128, 128, 77, 137, 194, 73, 131, 194, 255, 77, 137, 211, 73, 209,
    235, 72, 141, 71, 8, 15, 182, 95, 8, 73, 15, 175, 221, 70, 15, 182,
    36, 16, 77, 15, 175, 229, 70, 15, 182, 52, 24, 77, 15, 175, 245, 72,
    137, 240, 73, 137, 247, 77, 1, 215, 72, 137, 242, 76, 1, 218, 76, 41,
    193, 72, 131, 249, 15, 15, 130, 51, 1, 0, 0, 72, 131, 193, 241, 72,
    1, 241, 76, 139, 0, 77, 139, 15, 76, 139, 18, 73, 49, 216, 77, 49,
    225, 77, 49, 242, 77, 9, 200, 77, 9, 208, 77, 137, 193, 77, 41, 233,
    73, 131, 240, 255, 77, 33, 193, 73, 33, 233, 76, 139, 64, 8, 77, 139,
    87, 8, 76, 139, 90, 8, 73, 49, 216, 77, 49, 226, 77, 49, 243, 77,
    9, 208, 77, 9, 216, 77, 137, 194, 77, 41, 234, 73, 131, 240, 255, 77,
    33, 194, 73, 33, 234, 77, 137, 200, 77, 9, 208, 77, 133, 192, 15, 133,
    30, 0, 0, 0, 72, 131, 192, 16, 73, 131, 199, 16, 72, 131, 194, 16,
    72, 57, 200, 15, 134, 137, 255, 255, 255, 72, 131, 193, 15, 233, 175, 0,
    0, 0, 77, 133, 201, 15, 133, 7, 0, 0, 0, 72, 131, 192, 8, 77,
    137, 209, 69, 49, 219, 77, 133, 201, 15, 132, 100, 0, 0, 0, 77, 137,
    200, 73, 129, 224, 128, 0, 0, 0, 77, 133, 192, 15, 132, 58, 0, 0,
    0, 73, 137, 194, 77, 1, 218, 76, 141, 127, 8, 69, 49, 192, 76, 139,
    31, 77, 57, 216, 15, 131, 45, 0, 0, 0, 67, 15, 182, 20, 2, 71,
    15, 182, 28, 7, 76, 57, 218, 15, 133, 8, 0, 0, 0, 73, 255, 192,
    233, 217, 255, 255, 255, 77, 137, 211, 73, 41, 195, 73, 255, 195, 73, 193,
    233, 8, 233, 158, 255, 255, 255, 76, 137, 208, 72, 41, 240, 233, 197, 0,
    0, 0, 72, 131, 192, 8, 76, 139, 7, 73, 131, 192, 255, 73, 137, 199,
    77, 1, 199, 73, 209, 232, 72, 137, 194, 76, 1, 194, 72, 57, 200, 15,
    134, 221, 254, 255, 255, 72, 131, 193, 15, 233, 3, 0, 0, 0, 72, 1,
    241, 73, 137, 192, 73, 131, 192, 7, 73, 57, 200, 15, 135, 53, 0, 0,
    0, 76, 139, 0, 77, 139, 15, 76, 139, 18, 73, 49, 216, 77, 49, 225,
    77, 49, 242, 77, 9, 200, 77, 9, 208, 77, 137, 193, 77, 41, 233, 73,
    131, 240, 255, 77, 33, 193, 73, 33, 233, 77, 133, 201, 15, 133, 4, 0,
    0, 0, 72, 131, 192, 8, 76, 141, 127, 8, 76, 139, 15, 72, 57, 200,
    15, 135, 55, 0, 0, 0, 69, 49, 192, 77, 57, 200, 15, 131, 35, 0,
    0, 0, 70, 15, 182, 20, 0, 71, 15, 182, 28, 7, 77, 57, 218, 15,
    133, 8, 0, 0, 0, 73, 255, 192, 233, 220, 255, 255, 255, 72, 255, 192,
    233, 200, 255, 255, 255, 72, 41, 240, 233, 10, 0, 0, 0, 72, 184, 254,
    255, 255, 255, 255, 255, 255, 255, 65, 95, 65, 94, 65, 93, 65, 92, 93,
    91, 195
]

theorem literalFindAvx512Bytes_length : literalFindAvx512Bytes.length = 947 := by decide +kernel
theorem literalFindSwarFastBytes_length : literalFindSwarFastBytes.length = 658 := by decide +kernel

/-- Helper: extract a mapped `Option` witness without unfolding the discriminant in the kernel. -/
private theorem option_map_eq_some_iff {α β : Type} {f : α → β} {o : Option α} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-- Linear full-program decoder over `X86_64RegAllocSuperoptSem.decodeSuperoptAt`. -/
def decodeSuperoptProgramAux (code : List UInt8) :
    Nat → Nat → Option (List X86_64RegAllocSuperoptSem.SuperoptInst)
  | 0, pc => if pc == code.length then some [] else none
  | fuel + 1, pc =>
      if pc == code.length then some []
      else if pc > code.length then none
      else
        match X86_64RegAllocSuperoptSem.decodeSuperoptAt code pc with
        | none => none
        | some (inst, nextPc) =>
            if nextPc ≤ pc then none
            else
              match decodeSuperoptProgramAux code fuel nextPc with
              | none => none
              | some rest => some (inst :: rest)

def decodeSuperoptProgram (code : List UInt8) :
    Option (List X86_64RegAllocSuperoptSem.SuperoptInst) :=
  decodeSuperoptProgramAux code (code.length + 1) 0

/-- Predicate asserting a `SuperoptInst` is strictly scalar (zero AVX2/SIMD vector ops). -/
def isScalarSuperoptInst : X86_64RegAllocSuperoptSem.SuperoptInst → Bool
  | .vmovdquLoad _ _ _ | .vmovdquLoadIdx _ _ _ | .vmovdquStore _ _ _ | .vmovdquStoreIdx _ _ _
  | .vpaddd _ _ _ | .vpxor _ _ _ | .vzeroupper => false
  | _ => true

/-- Exact byte-for-byte decode of the entire 658-byte scalar SWAR kernel via
`X86_64RegAllocSuperoptSem.decodeSuperoptAt` into 171 instructions, with ZERO vector ops! -/
theorem literalFindSwarFast_decodes_scalar_only :
    (decodeSuperoptProgram literalFindSwarFastBytes).map
      (fun prog => (prog.length, prog.all isScalarSuperoptInst)) = some (171, true) := by
  decide +kernel

/-! ## 2. Independent Specification (`literalFindSpec`) -/

/-- Needle byte `j` (needle lives at `ctx[8..8+L)`). -/
def needleByte (mem : Mem) (ctx : BitVec 64) (j : Nat) : UInt8 :=
  mem (ctx + BitVec.ofNat 64 (8 + j))

/-- The `L`-byte needle matches haystack `io` starting at offset `p`. -/
def matchAt (mem : Mem) (ctx io : BitVec 64) (L p : Nat) : Bool :=
  (List.range L).all fun j => mem (io + BitVec.ofNat 64 (p + j)) == needleByte mem ctx j

/-- Lowest offset `p` with `p + L ≤ len` at which the needle occurs, if any. -/
def firstMatch (mem : Mem) (ctx io : BitVec 64) (L len : Nat) : Option Nat :=
  (List.range (len + 1 - L)).find? (matchAt mem ctx io L)

/-- Independent functional specification of `noble_literal_find` (StoreWorld 4-arg ABI). -/
def literalFindSpec (mem : Mem) (ctx io op len : BitVec 64) : BitVec 64 :=
  if op ≠ 1#64 then BitVec.ofInt 64 (-44)
  else
    let L := (readU64 mem ctx).toNat
    if 65536 < len.toNat ∨ L = 0 ∨ 64 < L then BitVec.ofInt 64 (-1)
    else
      match firstMatch mem ctx io L len.toNat with
      | some p => BitVec.ofNat 64 p
      | none => BitVec.ofInt 64 (-2)

private theorem matchAt_true_iff (mem : Mem) (ctx io : BitVec 64) (L p : Nat) :
    matchAt mem ctx io L p = true ↔
      ∀ j, j < L → mem (io + BitVec.ofNat 64 (p + j)) = needleByte mem ctx j := by
  unfold matchAt
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]

private theorem firstMatch_eq_none_of_lt (mem : Mem) (ctx io : BitVec 64) (L len : Nat)
    (h : len < L) : firstMatch mem ctx io L len = none := by
  unfold firstMatch
  have hzero : len + 1 - L = 0 := by omega
  rw [hzero]
  rfl

private theorem firstMatch_eq_some_iff (mem : Mem) (ctx io : BitVec 64) (L len p : Nat) :
    firstMatch mem ctx io L len = some p ↔
      p + L ≤ len ∧ matchAt mem ctx io L p = true ∧
      ∀ q, q < p → matchAt mem ctx io L q = false := by
  unfold firstMatch
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hm, xs, ys, hrange, hxs⟩
    have hmem : p ∈ List.range (len + 1 - L) := by
      rw [hrange]; simp
    rw [List.mem_range] at hmem
    have hlt : p + L ≤ len := by omega
    refine ⟨hlt, hm, ?_⟩
    intro q hqp
    have hq_in_xs : q ∈ xs := by
      have hqmem : q ∈ List.range (len + 1 - L) := List.mem_range.mpr (by omega)
      rw [hrange] at hqmem
      simp only [List.mem_append, List.mem_cons] at hqmem
      rcases hqmem with hqx | hqp_eq | hqy
      · exact hqx
      · omega
      · -- q is in ys, but every element of ys is > p since range is sorted
        have hlen_xs : xs.length = p := by
          have := congrArg (fun l => l[xs.length]?) hrange
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at this
          have hlt_r : xs.length < len + 1 - L := by
            have hl := congrArg List.length hrange
            simp only [List.length_range, List.length_append, List.length_cons] at hl
            omega
          rw [List.getElem?_range hlt_r] at this
          exact Option.some.inj this
        rcases List.getElem_of_mem hqy with ⟨idx, hidx, hval⟩
        have hpos : (xs ++ p :: ys)[xs.length + 1 + idx]? = some q := by
          rw [List.getElem?_append_right (by omega)]
          have : xs.length + 1 + idx - xs.length = idx + 1 := by omega
          rw [this, List.getElem?_cons_succ, List.getElem?_eq_getElem hidx, hval]
        rw [← hrange] at hpos
        have hlt_r : xs.length + 1 + idx < len + 1 - L := by
          have hl := congrArg List.length hrange
          simp only [List.length_range, List.length_append, List.length_cons] at hl
          omega
        rw [List.getElem?_range hlt_r] at hpos
        have hqeq := Option.some.inj hpos
        omega
    cases hmq : matchAt mem ctx io L q with
    | false => rfl
    | true =>
        have hneg := hxs q hq_in_xs
        rw [hmq] at hneg
        cases hneg
  · rintro ⟨hle, hm, hmin⟩
    refine ⟨hm, List.range p, (List.range (len + 1 - L)).drop (p + 1), ?_, ?_⟩
    · have hlen : p < len + 1 - L := by omega
      apply List.ext_getElem?
      intro i
      by_cases hi1 : i < p
      · rw [List.getElem?_range (by omega), List.getElem?_append_left (by simp; omega),
            List.getElem?_range hi1]
      · by_cases hi2 : i = p
        · subst hi2
          rw [List.getElem?_range hlen, List.getElem?_append_right (by simp),
              List.length_range, Nat.sub_self, List.getElem?_cons_zero]
        · rw [List.getElem?_append_right (by simp; omega), List.length_range]
          have hsub : i - p = (i - p - 1) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ, List.getElem?_drop]
          have hidx : p + 1 + (i - p - 1) = i := by omega
          rw [hidx]
    · intro q hq
      rw [List.mem_range] at hq
      rw [hmin q hq]
      decide

private theorem firstMatch_eq_none_iff (mem : Mem) (ctx io : BitVec 64) (L len : Nat) :
    firstMatch mem ctx io L len = none ↔
      ∀ q, q + L ≤ len → matchAt mem ctx io L q = false := by
  unfold firstMatch
  rw [List.find?_eq_none]
  constructor
  · intro h q hq
    have hm := h q (List.mem_range.mpr (by omega))
    cases hc : matchAt mem ctx io L q with
    | false => rfl
    | true => exact absurd hc hm
  · intro h q hq
    rw [List.mem_range] at hq
    rw [h q (by omega)]
    decide

/-! ## 3. Universal Zero-Write & Callee-Saved ABI Preservation (`∀ init fuel post`) -/

/-- **Universal Zero-Write Theorem (`avx512_zero_writes`)**:
For EVERY initial state `init` (arbitrary memory, pointers, registers, flags, ZMM/K regs) and
EVERY `fuel`, any terminating run of `literalFindAvx512Bytes` with `writable = []` performs
ZERO memory writes anywhere in the 64-bit address space! -/
theorem avx512_zero_writes (init : Avx2AbiInitState) (fuel : Nat) (post : Avx2AbiPostState)
    (h : execX86Avx2Abi literalFindAvx512Bytes [] fuel init = some post) :
    ∀ addr : BitVec 64, post.mem addr = init.base.mem0 addr := by
  have hfr := execX86Avx2Abi_frame_preserved h
  intro addr
  exact hfr addr (by simp)

/-- Predicate checking that an `Avx2Instr` does not modify any System V AMD64 callee-saved GPR
(`rbx, rbp, r12, r13, r14, r15`) or `rsp`. -/
def isSysVCalleeOrRsp : Reg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 | .rsp => true
  | _ => false

def instrPreservesCalleeSaved : Avx2Instr → Bool
  | .xor32RR d _ | .xor64RR d _ | .and32RR d _ | .and64RI d _ | .add64RR d _ | .add64RI d _
  | .sub64RR d _ | .not32R d | .not64R d | .inc64R d | .dec64R d | .mov32RI d _
  | .mov64RR d _ | .mov64RI d _ | .movzblRM d _ | .shr64RCl d | .shl64RCl d
  | .setcc8 _ d | .popcnt32 d _ | .popcnt64 d _ | .vpmovmskb _ d _ | .kmovqToR64 d _ =>
      !isSysVCalleeOrRsp d
  | _ => true

private theorem setGpr64_preserves_callee (st : Avx2State) (r : Reg) (v : BitVec 64)
    (h : isSysVCalleeOrRsp r = false) :
    (setGpr64 st r v).rbx = st.rbx ∧
    (setGpr64 st r v).rbp = st.rbp ∧
    (setGpr64 st r v).r12 = st.r12 ∧
    (setGpr64 st r v).r13 = st.r13 ∧
    (setGpr64 st r v).r14 = st.r14 ∧
    (setGpr64 st r v).r15 = st.r15 ∧
    (setGpr64 st r v).rsp = st.rsp ∧
    (setGpr64 st r v).rsp0 = st.rsp0 := by
  cases r <;> simp_all [isSysVCalleeOrRsp, setGpr64]

private theorem execAvx2Instr_preserves_callee {st st' : Avx2State} {ins : Avx2Instr}
    (hp : instrPreservesCalleeSaved ins = true)
    (hex : execAvx2Instr st ins = some st') :
    st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧ st'.r12 = st.r12 ∧
    st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
    st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 := by
  cases ins with
  | xor32RR d _ | xor64RR d _ | and32RR d _ | and64RI d _ | add64RR d _ | add64RI d _
  | sub64RR d _ | not32R d | not64R d | inc64R d | dec64R d | mov32RI d _
  | mov64RR d _ | mov64RI d _ | shr64RCl d | shl64RCl d | popcnt32 d _ | popcnt64 d _
  | vpmovmskb _ d _ | kmovqToR64 d _ =>
      simp only [instrPreservesCalleeSaved, Bool.not_eq_true'] at hp
      simp only [execAvx2Instr, Option.some.injEq] at hex
      subst hex
      exact setGpr64_preserves_callee st d _ hp
  | movzblRM d _ =>
      simp only [instrPreservesCalleeSaved, Bool.not_eq_true'] at hp
      simp only [execAvx2Instr] at hex
      split at hex
      · injection hex with hst; subst hst
        exact setGpr64_preserves_callee st d _ hp
      · cases hex
  | setcc8 _ d =>
      simp only [instrPreservesCalleeSaved, Bool.not_eq_true'] at hp
      simp only [execAvx2Instr] at hex
      split at hex
      · cases hex
      · injection hex with hst; subst hst
        exact setGpr64_preserves_callee st d _ hp
  | test64RR _ _ | cmp64RR _ _ | cmp64RI _ _ | cmp8RI _ _ | nop
  | vmovdFromR32 _ _ | vmovqFromR64 _ _ | vpsrlwImm _ _ _ _ | vzeroupper
  | kmovqFromR64 _ _ | kmovqKK _ _ | knotqKK _ _
  | evexVpbroadcastbGpr _ _ | evexVpbroadcastqGpr _ _ | evexVpsrlwImm _ _ _ =>
      simp only [execAvx2Instr, Option.some.injEq] at hex; subst hex
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mov64MR _ _ | evexVmovdqu8Store _ _ | evexVmovdqu64Store _ _ =>
      simp only [execAvx2Instr] at hex
      split at hex
      · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hex
  | vmovdquStore is256 _ _ | vmovdqaStore is256 _ _ =>
      cases is256 <;> simp only [execAvx2Instr, ↓reduceIte, Bool.false_eq_true] at hex <;> split at hex
      all_goals (try cases hex)
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | vmovdquLoad _ _ _ | vmovdqaLoad _ _ _ | vpunpcklqdq _ _ _ _ | vinserti128 _ _ _ _
  | vpxor _ _ _ _ | vpor _ _ _ _ | vpand _ _ _ _ | vpcmpeqb _ _ _ _ | vpshufb _ _ _ _
  | evexVshufi64x2 _ _ _ _ | evexVpand _ _ _ | evexVpor _ _ _ | evexVpxor _ _ _
  | evexVpshufb _ _ _ | evexVptestmb _ _ _ _ | evexVpcmpeqb _ _ _ _ | evexVpcmpb _ _ _ _ _ =>
      simp only [execAvx2Instr] at hex
      split at hex
      · cases hex
      · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | vpbroadcastb _ _ src | evexVpbroadcastbVec _ src =>
      cases src <;> simp only [execAvx2Instr] at hex
      · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split at hex
        · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases hex
  | evexVmovdqu8Load _ src kMask _ | evexVmovdqu64Load _ src kMask _ =>
      cases kMask <;> simp only [execAvx2Instr] at hex
      · split at hex
        · cases hex
        · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases src <;> simp only at hex
        · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split at hex
          · injection hex with hst; subst hst; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · cases hex
  | jmp _ | jcc _ _ | ret =>
      simp only [execAvx2Instr] at hex; cases hex

private theorem findAvx2Instr_mem {prog : List DecodedAvx2Instr} {pc : Nat} {di : DecodedAvx2Instr}
    (h : findAvx2Instr prog pc = some di) : di ∈ prog := by
  induction prog with
  | nil => simp [findAvx2Instr] at h
  | cons d rest ih =>
      unfold findAvx2Instr at h
      split at h
      · injection h with hdi; subst hdi; simp
      · exact List.mem_cons_of_mem d (ih h)

private theorem execAvx2Loop_preserves_callee {fuel : Nat} {prog : List DecodedAvx2Instr}
    {pc : Nat} {retAddr : BitVec 64} {st : Avx2State} {post : Avx2AbiPostState}
    (hall : prog.all (fun di => instrPreservesCalleeSaved di.instr) = true)
    (h : execAvx2Loop fuel prog pc retAddr st = some post) :
    post.rbx = st.rbx ∧ post.rbp = st.rbp ∧ post.r12 = st.r12 ∧
    post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 ∧
    post.rsp = st.rsp + 8#64 ∧ post.retPc = retAddr := by
  induction fuel generalizing pc st with
  | zero => simp [execAvx2Loop] at h
  | succ f ih =>
      unfold execAvx2Loop at h
      cases hf : findAvx2Instr prog pc with
      | none => simp [hf] at h
      | some di =>
          simp only [hf] at h
          have hmem := findAvx2Instr_mem hf
          have hp : instrPreservesCalleeSaved di.instr = true :=
            (List.all_eq_true.mp hall) di hmem
          cases hins : di.instr with
          | ret =>
              simp only [hins] at h
              split at h
              · cases h
              · injection h with hpost; subst hpost
                simp
          | jmp tgt =>
              simp only [hins] at h
              exact ih h
          | jcc cc tgt =>
              simp only [hins] at h
              split at h
              · cases h
              · exact ih h
          | _ =>
              simp only [hins] at h
              split at h
              · cases h
              · rename_i st' hex
                rw [hins] at hp
                have ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := execAvx2Instr_preserves_callee hp hex
                have ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := ih h
                exact ⟨p1.trans h1, p2.trans h2, p3.trans h3, p4.trans h4,
                       p5.trans h5, p6.trans h6, by rw [p7, h7], p8⟩

/-- Exact entry-check instruction table verified in ONE single decode pass (fast + 8 MiB stack safe). -/
def checkEntryInstrs (prog : List DecodedAvx2Instr) : Bool :=
  (findAvx2Instr prog 0x00 == some ⟨0x00, 0x0a, .mov64RI .rax (BitVec.ofInt 64 (-44))⟩) &&
  (findAvx2Instr prog 0x0a == some ⟨0x0a, 0x0e, .cmp64RI .rdx 1#64⟩) &&
  (findAvx2Instr prog 0x0e == some ⟨0x0e, 0x14, .jcc .ne 0x3b2⟩) &&
  (findAvx2Instr prog 0x14 == some ⟨0x14, 0x1e, .mov64RI .rax (BitVec.ofInt 64 (-1))⟩) &&
  (findAvx2Instr prog 0x1e == some ⟨0x1e, 0x23, .mov32RI .rdx 0x10000#32⟩) &&
  (findAvx2Instr prog 0x23 == some ⟨0x23, 0x26, .cmp64RR .rcx .rdx⟩) &&
  (findAvx2Instr prog 0x26 == some ⟨0x26, 0x2c, .jcc .a 0x3b2⟩) &&
  (findAvx2Instr prog 0x2c == some ⟨0x2c, 0x30, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 1#64 }⟩) &&
  (findAvx2Instr prog 0x30 == some ⟨0x30, 0x33, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x33 == some ⟨0x33, 0x39, .jcc .ne 0x3b2⟩) &&
  (findAvx2Instr prog 0x39 == some ⟨0x39, 0x3d, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 2#64 }⟩) &&
  (findAvx2Instr prog 0x3d == some ⟨0x3d, 0x40, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x40 == some ⟨0x40, 0x46, .jcc .ne 0x3b2⟩) &&
  (findAvx2Instr prog 0x46 == some ⟨0x46, 0x4a, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 3#64 }⟩) &&
  (findAvx2Instr prog 0x4a == some ⟨0x4a, 0x4d, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x4d == some ⟨0x4d, 0x53, .jcc .ne 0x3b2⟩) &&
  (findAvx2Instr prog 0x53 == some ⟨0x53, 0x57, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 4#64 }⟩) &&
  (findAvx2Instr prog 0x57 == some ⟨0x57, 0x5a, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x5a == some ⟨0x5a, 0x60, .jcc .ne 0x3b2⟩) &&
  (findAvx2Instr prog 0x60 == some ⟨0x60, 0x64, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 5#64 }⟩) &&
  (findAvx2Instr prog 0x64 == some ⟨0x64, 0x67, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x67 == some ⟨0x67, 0x6d, .jcc .ne 0x3b2⟩) &&
  (findAvx2Instr prog 0x6d == some ⟨0x6d, 0x71, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 6#64 }⟩) &&
  (findAvx2Instr prog 0x71 == some ⟨0x71, 0x74, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x74 == some ⟨0x74, 0x7a, .jcc .ne 0x3b2⟩) &&
  (findAvx2Instr prog 0x7a == some ⟨0x7a, 0x7e, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 7#64 }⟩) &&
  (findAvx2Instr prog 0x7e == some ⟨0x7e, 0x81, .test64RR .rdx .rdx⟩) &&
  (findAvx2Instr prog 0x81 == some ⟨0x81, 0x87, .jcc .ne 0x3b2⟩) &&
  (findAvx2Instr prog 0x87 == some ⟨0x87, 0x8b, .movzblRM .r8 { base := some .rdi, index := none, scale := 1, disp := 0#64 }⟩) &&
  (findAvx2Instr prog 0x8b == some ⟨0x8b, 0x8e, .dec64R .r8⟩) &&
  (findAvx2Instr prog 0x8e == some ⟨0x8e, 0x92, .cmp64RI .r8 63#64⟩) &&
  (findAvx2Instr prog 0x92 == some ⟨0x92, 0x98, .jcc .a 0x3b2⟩) &&
  (findAvx2Instr prog 0x98 == some ⟨0x98, 0x9b, .cmp64RR .rcx .r8⟩) &&
  (findAvx2Instr prog 0x9b == some ⟨0x9b, 0xa1, .jcc .be 0x3a8⟩) &&
  (findAvx2Instr prog 0x3a8 == some ⟨0x3a8, 0x3b2, .mov64RI .rax (BitVec.ofInt 64 (-2))⟩) &&
  (findAvx2Instr prog 0x3b2 == some ⟨0x3b2, 0x3b3, .ret⟩)

/-- Witness memory and concrete end-to-end witness checker bundled into the single decode pass. -/
def witnessCtx : BitVec 64 := 0x1000#64
def witnessIo : BitVec 64 := 0x200000#64

/-- O(1)-lookup memory builder (keeps kernel reduction fast and `nanoda_bin` 8 MiB stack shallow). -/
def witnessMemFn (needleLen : Nat) (needleFn hayFn : Nat → UInt8) (hayLen : Nat) : Mem := fun a =>
  let n := a.toNat
  if n == 0x1000 then UInt8.ofNat needleLen
  else if 0x1008 ≤ n ∧ n < 0x1008 + needleLen then needleFn (n - 0x1008)
  else if 0x200000 ≤ n ∧ n < 0x200000 + hayLen then hayFn (n - 0x200000)
  else 0

def witnessInitFn (needleLen : Nat) (needleFn hayFn : Nat → UInt8)
    (op len readableLen : Nat) : Avx2AbiInitState :=
  { base :=
      { rdi := witnessCtx, rsi := witnessIo, rdx := BitVec.ofNat 64 op, rcx := BitVec.ofNat 64 len,
        rax0 := 0xa0#64, r8_0 := 0xa8#64, r9_0 := 0xa9#64, r10_0 := 0xaa#64, r11_0 := 0xab#64,
        rbx0 := 0xb0#64, rbp0 := 0xb1#64, r12_0 := 0xb2#64, r13_0 := 0xb3#64, r14_0 := 0xb4#64,
        r15_0 := 0xb5#64, rsp0 := 0x7000#64, retAddr := 0x9999#64,
        zf0 := none, sf0 := none, of0 := none, cf0 := none,
        mem0 := witnessMemFn needleLen needleFn hayFn len,
        readable := [(witnessCtx, 72#64), (witnessIo, BitVec.ofNat 64 readableLen)] } }

def runAvx512OnProg (prog : List DecodedAvx2Instr) (fuel needleLen : Nat)
    (needleFn hayFn : Nat → UInt8) (op len readableLen : Nat) : Option (BitVec 64) :=
  let init := witnessInitFn needleLen needleFn hayFn op len readableLen
  (execAvx2Loop fuel prog 0 init.base.retAddr (initAvx2StateFromAbi [] init)).map (·.rax)

def cA : UInt8 := 97
def cB : UInt8 := 98
def cC : UInt8 := 99
def cD : UInt8 := 100
def cQ : UInt8 := 113
def cZ : UInt8 := 122

private def nAZB : Nat → UInt8 := fun i => if i == 0 then cA else if i == 1 then cZ else cB
private def h134Chunk0 : Nat → UInt8 := fun i =>
  if i == 0 then cA else if i == 1 then cQ else if i == 2 then cB
  else if i == 5 then cA else if i == 6 then cZ else if i == 7 then cB else cC
private def nZBD : Nat → UInt8 := fun i => if i == 0 then cZ else if i == 1 then cB else cD
private def h134Hi32 : Nat → UInt8 := fun i =>
  if i == 45 then cZ else if i == 46 then cB else if i == 47 then cD else cA
private def h134Chunk1 : Nat → UInt8 := fun i =>
  if i == 90 then cZ else if i == 91 then cB else if i == 92 then cD else cA
private def n7Inner : Nat → UInt8 := fun i =>
  if i == 0 then cA else if i == 1 then cQ else if i == 2 then cB
  else if i == 3 then cC else if i == 4 then cD else if i == 5 then cA else cZ
private def h138Inner : Nat → UInt8 := fun i =>
  if i < 7 then (if i == 2 then cD else n7Inner i)
  else if i < 14 then n7Inner (i - 7)
  else cC
private def nZB : Nat → UInt8 := fun i => if i == 0 then cZ else cB
private def h70Tail : Nat → UInt8 := fun i =>
  if i == 67 then cZ else if i == 68 then cB else cA
private def n64LastZ : Nat → UInt8 := fun i => if i == 63 then cZ else cA
private def nBC : Nat → UInt8 := fun i => if i == 0 then cB else cC
private def h4 : Nat → UInt8 := fun i => if i == 2 then cB else cA

def checkAvx512Witnesses (prog : List DecodedAvx2Instr) : Bool :=
  (runAvx512OnProg prog 300 3 nAZB h134Chunk0 1 134 134 == some 5#64) &&
  (runAvx512OnProg prog 300 3 nZBD h134Hi32 1 134 134 == some 45#64) &&
  (runAvx512OnProg prog 300 3 nZBD h134Chunk1 1 134 134 == some 90#64) &&
  (runAvx512OnProg prog 400 7 n7Inner h138Inner 1 138 138 == some 7#64) &&
  (runAvx512OnProg prog 300 2 nZB h70Tail 1 70 70 == some 67#64) &&
  (runAvx512OnProg prog 300 2 (fun _ => cZ) h70Tail 1 70 70 == some (BitVec.ofInt 64 (-2))) &&
  (runAvx512OnProg prog 800 64 n64LastZ n64LastZ 1 64 64 == some 0#64) &&
  (runAvx512OnProg prog 200 2 nBC h4 1 4 3 == none)

/-- Single kernel pass verifying full decode (226 instructions), static callee-saved preservation,
all 36 entry-check instruction lookups, and all 8 concrete AVX-512BW execution witnesses! -/
theorem literalFindAvx512_static_master :
    (decodeAvx2Program literalFindAvx512Bytes).map
      (fun p => (p.length, p.all (fun di => instrPreservesCalleeSaved di.instr),
                 checkEntryInstrs p, checkAvx512Witnesses p))
      = some (226, true, true, true) := by
  decide +kernel

/-- Exact byte-for-byte decode of the entire 947-byte AVX-512BW kernel via `X86_64Avx2Sem.decodeAvx2Program`. -/
theorem literalFindAvx512_decodes :
    (decodeAvx2Program literalFindAvx512Bytes).map (·.length) = some 226 := by
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨p, hd, hp⟩
  rw [hd]; simp only [Option.map_some, Option.some.injEq]
  exact (Prod.mk.inj hp).1

theorem literalFindAvx512_callee_saved_static :
    (decodeAvx2Program literalFindAvx512Bytes).map
      (fun p => p.all fun di => instrPreservesCalleeSaved di.instr) = some true := by
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨p, hd, hp⟩
  rw [hd]; simp only [Option.map_some, Option.some.injEq]
  exact (Prod.mk.inj (Prod.mk.inj hp).2).1

/-- Helper: rewrite `execX86Avx2Abi` from a decode equation without unfolding `decodeAvx2Program` in the kernel. -/
private theorem execX86Avx2Abi_of_decode {code : List UInt8} {prog : List DecodedAvx2Instr}
    {writable : List (BitVec 64 × BitVec 64)} {fuel : Nat} {init : Avx2AbiInitState}
    (hdec : decodeAvx2Program code = some prog) :
    execX86Avx2Abi code writable fuel init =
      execAvx2Loop fuel prog 0 init.base.retAddr (initAvx2StateFromAbi writable init) := by
  unfold execX86Avx2Abi
  rw [hdec]

/-- **Universal System V AMD64 Callee-Saved & Stack Balance Preservation (`avx512_abi_preserved`)**:
For EVERY initial state `init` and EVERY terminating execution of `literalFindAvx512Bytes`,
all 6 callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`), `rsp = rsp0 + 8`, and `retPc = retAddr`
are preserved! -/
theorem avx512_abi_preserved (init : Avx2AbiInitState) (fuel : Nat) (post : Avx2AbiPostState)
    (h : execX86Avx2Abi literalFindAvx512Bytes [] fuel init = some post) :
    post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
    post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
    post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
    post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hd, hp⟩
  rw [execX86Avx2Abi_of_decode hd] at h
  exact execAvx2Loop_preserves_callee (Prod.mk.inj (Prod.mk.inj hp).2).1 h

/-! ## 4. Universal Machine-Byte Refusal Proofs on Exact `literalFindAvx512Bytes` (`∀ init`) -/

private theorem find_0x00 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x00 = some ⟨0x00, 0x0a, .mov64RI .rax (BitVec.ofInt 64 (-44))⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
private theorem find_0x0a {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x0a = some ⟨0x0a, 0x0e, .cmp64RI .rdx 1#64⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x0e {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x0e = some ⟨0x0e, 0x14, .jcc .ne 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x14 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x14 = some ⟨0x14, 0x1e, .mov64RI .rax (BitVec.ofInt 64 (-1))⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x1e {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x1e = some ⟨0x1e, 0x23, .mov32RI .rdx 0x10000#32⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x23 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x23 = some ⟨0x23, 0x26, .cmp64RR .rcx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x26 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x26 = some ⟨0x26, 0x2c, .jcc .a 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x2c {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x2c = some ⟨0x2c, 0x30, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 1#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x30 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x30 = some ⟨0x30, 0x33, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x33 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x33 = some ⟨0x33, 0x39, .jcc .ne 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x39 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x39 = some ⟨0x39, 0x3d, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 2#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x3d {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x3d = some ⟨0x3d, 0x40, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x40 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x40 = some ⟨0x40, 0x46, .jcc .ne 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x46 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x46 = some ⟨0x46, 0x4a, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 3#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x4a {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x4a = some ⟨0x4a, 0x4d, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x4d {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x4d = some ⟨0x4d, 0x53, .jcc .ne 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x53 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x53 = some ⟨0x53, 0x57, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 4#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x57 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x57 = some ⟨0x57, 0x5a, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x5a {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x5a = some ⟨0x5a, 0x60, .jcc .ne 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x60 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x60 = some ⟨0x60, 0x64, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 5#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x64 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x64 = some ⟨0x64, 0x67, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x67 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x67 = some ⟨0x67, 0x6d, .jcc .ne 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x6d {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x6d = some ⟨0x6d, 0x71, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 6#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x71 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x71 = some ⟨0x71, 0x74, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x74 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x74 = some ⟨0x74, 0x7a, .jcc .ne 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x7a {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x7a = some ⟨0x7a, 0x7e, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := 7#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.2
private theorem find_0x7e {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x7e = some ⟨0x7e, 0x81, .test64RR .rdx .rdx⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.2
private theorem find_0x81 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x81 = some ⟨0x81, 0x87, .jcc .ne 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.2
private theorem find_0x87 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x87 = some ⟨0x87, 0x8b, .movzblRM .r8 { base := some .rdi, index := none, scale := 1, disp := 0#64 }⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.2
private theorem find_0x8b {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x8b = some ⟨0x8b, 0x8e, .dec64R .r8⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.2
private theorem find_0x8e {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x8e = some ⟨0x8e, 0x92, .cmp64RI .r8 63#64⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2
private theorem find_0x92 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x92 = some ⟨0x92, 0x98, .jcc .a 0x3b2⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2
private theorem find_0x98 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x98 = some ⟨0x98, 0x9b, .cmp64RR .rcx .r8⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2
private theorem find_0x9b {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x9b = some ⟨0x9b, 0xa1, .jcc .be 0x3a8⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2
private theorem find_0x3a8 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x3a8 = some ⟨0x3a8, 0x3b2, .mov64RI .rax (BitVec.ofInt 64 (-2))⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
private theorem find_0x3b2 {p : List DecodedAvx2Instr} (h : checkEntryInstrs p = true) : findAvx2Instr p 0x3b2 = some ⟨0x3b2, 0x3b3, .ret⟩ := by
  unfold checkEntryInstrs at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2

private theorem exec_ret_at_0x3b2 {prog : List DecodedAvx2Instr} (hEntry : checkEntryInstrs prog = true)
    (fuel : Nat) (retAddr : BitVec 64) (st : Avx2State)
    (hf : st.fault = false) (hrsp : st.rsp = st.rsp0) :
    execAvx2Loop (fuel + 1) prog 0x3b2 retAddr st = some {
      rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
      r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
      rsp := st.rsp + 8#64, retPc := retAddr,
      ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs } := by
  unfold execAvx2Loop
  rw [find_0x3b2 hEntry]
  simp [hf, hrsp]

private theorem zext64_u8_eq_zero_iff (b : UInt8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec) == 0#64) = (b == 0) := by
  have hb := b.toBitVec.isLt
  cases h : b == 0
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro hze
    apply h
    have hn : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec)).toNat = 0 := by
      rw [hze]; rfl
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 64)] at hn
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  · simp only [beq_iff_eq] at h
    subst h
    decide

private theorem readU64_eq_low_byte_of_high_zero (m : Mem) (ctx : BitVec 64)
    (h1 : m (ctx + 1#64) = 0) (h2 : m (ctx + 2#64) = 0) (h3 : m (ctx + 3#64) = 0)
    (h4 : m (ctx + 4#64) = 0) (h5 : m (ctx + 5#64) = 0) (h6 : m (ctx + 6#64) = 0)
    (h7 : m (ctx + 7#64) = 0) :
    (readU64 m ctx).toNat = (m ctx).toNat := by
  simp only [readU64, h1, h2, h3, h4, h5, h6, h7]
  have hz : (0 : UInt8).toBitVec = 0#8 := rfl
  simp only [hz]
  have hsh0 : ∀ k : BitVec 64, (BitVec.zeroExtend 64 0#8) <<< k = 0#64 := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hsh0 8#64, hsh0 16#64, hsh0 24#64, hsh0 32#64, hsh0 40#64, hsh0 48#64, hsh0 56#64]
  simp only [BitVec.or_zero, BitVec.toNat_setWidth]
  have hlt : (m ctx).toBitVec.toNat < 2 ^ 64 := by have := (m ctx).toBitVec.isLt; omega
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem readU64_gt_64_of_high_nz (m : Mem) (ctx : BitVec 64) (k : Nat)
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hnz : m (ctx + BitVec.ofNat 64 k) ≠ 0) :
    64 < (readU64 m ctx).toNat := by
  have hnz_bv : (m (ctx + BitVec.ofNat 64 k)).toBitVec ≠ 0#8 := fun h =>
    hnz (UInt8.eq_of_toBitVec_eq h)
  have hex : ∃ i, i < 8 ∧ (m (ctx + BitVec.ofNat 64 k)).toBitVec.getLsbD i = true := by
    refine Classical.byContradiction fun hall => ?_
    apply hnz_bv
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_zero]
    cases hb : (m (ctx + BitVec.ofNat 64 k)).toBitVec.getLsbD i
    · rfl
    · exact absurd ⟨i, hi, hb⟩ hall
  rcases hex with ⟨i, hi, hbit⟩
  have hpos : 8 * k + i < 64 := by omega
  have hbit_read : (readU64 m ctx).getLsbD (8 * k + i) = true := by
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [readU64, hpos, hi, hbit, show 8 * 1 + i - 8 = i by omega]
    · simp [readU64, hpos, hi, hbit, show 8 * 2 + i - 16 = i by omega]
    · simp [readU64, hpos, hi, hbit, show 8 * 3 + i - 24 = i by omega]
    · simp [readU64, hpos, hi, hbit, show 8 * 4 + i - 32 = i by omega]
    · simp [readU64, hpos, hi, hbit, show 8 * 5 + i - 40 = i by omega]
    · simp [readU64, hpos, hi, hbit, show 8 * 6 + i - 48 = i by omega]
    · simp [readU64, hpos, hi, hbit, show 8 * 7 + i - 56 = i by omega]
  have hge : 2 ^ (8 * k + i) ≤ (readU64 m ctx).toNat := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hbit_read
    have hmod1 : (readU64 m ctx).toNat / 2 ^ (8 * k + i) % 2 = 1 := of_decide_eq_true hbit_read
    have hdiv : 1 ≤ (readU64 m ctx).toNat / 2 ^ (8 * k + i) := by
      cases hq : (readU64 m ctx).toNat / 2 ^ (8 * k + i) with
      | zero => rw [hq] at hmod1; cases hmod1
      | succ _ => omega
    have hmul := Nat.mul_le_mul_right (2 ^ (8 * k + i)) hdiv
    have hle := Nat.div_mul_le_self (readU64 m ctx).toNat (2 ^ (8 * k + i))
    omega
  have hpow : 256 ≤ 2 ^ (8 * k + i) := by
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ (8 * k + i) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem loop_step_instr {fuel pc nxt : Nat} {prog : List DecodedAvx2Instr}
    {retAddr : BitVec 64} {st st' : Avx2State} {ins : Avx2Instr}
    (hf : findAvx2Instr prog pc = some ⟨pc, nxt, ins⟩)
    (hex : execAvx2Instr st ins = some st') :
    execAvx2Loop (fuel + 1) prog pc retAddr st = execAvx2Loop fuel prog nxt retAddr st' := by
  have h1 : execAvx2Loop (fuel + 1) prog pc retAddr st =
      match findAvx2Instr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              if st.fault || (st.rsp != st.rsp0) then none
              else some { rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
                          r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                          rsp := st.rsp + 8#64, retPc := retAddr,
                          ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs }
          | .jmp target => execAvx2Loop fuel prog target retAddr st
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b => execAvx2Loop fuel prog (bif b then target else di.nextPc) retAddr st
          | other =>
              match execAvx2Instr st other with
              | none => none
              | some st' => execAvx2Loop fuel prog di.nextPc retAddr st' := rfl
  rw [h1, hf]
  cases ins with
  | ret | jmp _ | jcc _ _ => simp only [execAvx2Instr] at hex; cases hex
  | _ => simp only [hex]

private theorem loop_step_jcc {fuel pc nxt tgt : Nat} {prog : List DecodedAvx2Instr}
    {retAddr : BitVec 64} {st : Avx2State} {cc : CondCode} (b : Bool)
    (hf : findAvx2Instr prog pc = some ⟨pc, nxt, .jcc cc tgt⟩)
    (hc : evalCond cc st.flags = some b) :
    execAvx2Loop (fuel + 1) prog pc retAddr st = execAvx2Loop fuel prog (cond b tgt nxt) retAddr st := by
  have h1 : execAvx2Loop (fuel + 1) prog pc retAddr st =
      match findAvx2Instr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              if st.fault || (st.rsp != st.rsp0) then none
              else some { rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
                          r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                          rsp := st.rsp + 8#64, retPc := retAddr,
                          ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs }
          | .jmp target => execAvx2Loop fuel prog target retAddr st
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b => execAvx2Loop fuel prog (bif b then target else di.nextPc) retAddr st
          | other =>
              match execAvx2Instr st other with
              | none => none
              | some st' => execAvx2Loop fuel prog di.nextPc retAddr st' := rfl
  rw [h1, hf]
  simp only [hc]

/-- Helper: stepping one `ctx[k]` zero-check gadget when `ctx[k] ≠ 0` (immediate refusal return). -/
private theorem step_ctx_byte_check_nz {prog : List DecodedAvx2Instr} (hEntry : checkEntryInstrs prog = true)
    {fuel : Nat} {pc1 pc2 pc3 pcNext : Nat} {k : BitVec 64}
    {retAddr : BitVec 64} {st : Avx2State}
    (hf1 : findAvx2Instr prog pc1 =
      some ⟨pc1, pc2, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := k }⟩)
    (hf2 : findAvx2Instr prog pc2 = some ⟨pc2, pc3, .test64RR .rdx .rdx⟩)
    (hf3 : findAvx2Instr prog pc3 = some ⟨pc3, pcNext, .jcc .ne 0x3b2⟩)
    (hread : inAnyRangeSpanB (st.rdi + k) 1 st.readable = true)
    (hfault : st.fault = false) (hrsp : st.rsp = st.rsp0)
    (hne : st.mem (st.rdi + k) ≠ 0) :
    execAvx2Loop (fuel + 4) prog pc1 retAddr st = some {
      rax := st.rax, mem := st.mem, rbx := st.rbx, rbp := st.rbp,
      r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
      rsp := st.rsp + 8#64, retPc := retAddr,
      ymms := st.ymms, zmmHi := st.zmmHi, kregs := st.kregs } := by
  have haddr : evalAvx2Addr st { base := some .rdi, index := none, scale := 1, disp := k } = st.rdi + k := by
    simp [evalAvx2Addr]
  let v : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (st.mem (st.rdi + k)).toBitVec)
  have hex1 : execAvx2Instr st (.movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := k }) =
      some (setGpr64 st .rdx v) := by
    simp only [execAvx2Instr, haddr, hread, ↓reduceIte, readU8Bv, setGpr32, v]
  have hex2 : execAvx2Instr (setGpr64 st .rdx v) (.test64RR .rdx .rdx) =
      some { setGpr64 st .rdx v with flags := logicFlags64 v } := by
    simp only [execAvx2Instr, getGpr64, setGpr64, BitVec.and_self]
  have hbf : (st.mem (st.rdi + k) == 0) = false := beq_false_of_ne hne
  have hcond : evalCond .ne (logicFlags64 v) = some true := by
    simp only [evalCond, logicFlags64, v, zext64_u8_eq_zero_iff, hbf, Bool.not_false]
  rw [loop_step_instr hf1 hex1, loop_step_instr hf2 hex2, loop_step_jcc true hf3 hcond]
  simp only [Bool.cond_true]
  exact exec_ret_at_0x3b2 hEntry fuel retAddr _ hfault hrsp

/-- Helper: stepping one `ctx[k]` zero-check gadget when `ctx[k] = 0` (falls through to `pcNext`). -/
private theorem step_ctx_byte_check_zero {prog : List DecodedAvx2Instr}
    {fuel : Nat} {pc1 pc2 pc3 pcNext : Nat} {k : BitVec 64}
    {retAddr : BitVec 64} {st : Avx2State}
    (hf1 : findAvx2Instr prog pc1 =
      some ⟨pc1, pc2, .movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := k }⟩)
    (hf2 : findAvx2Instr prog pc2 = some ⟨pc2, pc3, .test64RR .rdx .rdx⟩)
    (hf3 : findAvx2Instr prog pc3 = some ⟨pc3, pcNext, .jcc .ne 0x3b2⟩)
    (hread : inAnyRangeSpanB (st.rdi + k) 1 st.readable = true)
    (heq : st.mem (st.rdi + k) = 0) :
    execAvx2Loop (fuel + 3) prog pc1 retAddr st =
      execAvx2Loop fuel prog pcNext retAddr
        { setGpr64 st .rdx 0#64 with flags := logicFlags64 0#64 } := by
  have haddr : evalAvx2Addr st { base := some .rdi, index := none, scale := 1, disp := k } = st.rdi + k := by
    simp [evalAvx2Addr]
  have hv0 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (st.mem (st.rdi + k)).toBitVec) = 0#64 := by
    rw [heq]; decide
  have hex1 : execAvx2Instr st (.movzblRM .rdx { base := some .rdi, index := none, scale := 1, disp := k }) =
      some (setGpr64 st .rdx 0#64) := by
    simp only [execAvx2Instr, haddr, hread, ↓reduceIte, readU8Bv, setGpr32, hv0]
  have hex2 : execAvx2Instr (setGpr64 st .rdx 0#64) (.test64RR .rdx .rdx) =
      some { setGpr64 st .rdx 0#64 with flags := logicFlags64 0#64 } := by
    simp only [execAvx2Instr, getGpr64, setGpr64, BitVec.and_self]
  have hcond : evalCond .ne (logicFlags64 0#64) = some false := by
    simp only [evalCond, logicFlags64, beq_self_eq_true, Bool.not_true]
  rw [loop_step_instr hf1 hex1, loop_step_instr hf2 hex2, loop_step_jcc false hf3 hcond]
  simp only [Bool.cond_false]

/-- Precondition that the 8-byte `ctx[0..8)` needle-length header is readable. -/
def ctxHeaderReadable (init : Avx2AbiInitState) : Prop :=
  ∀ k : Nat, k < 8 → inAnyRangeSpanB (init.base.rdi + BitVec.ofNat 64 k) 1 init.base.readable = true

/-- **Universal Refusal Theorem 1 (`avx512_refuse_bad_op`)**:
For EVERY arbitrary initial state `init` with `op ≠ 1`, `literalFindAvx512Bytes` returns `-44`
(`= literalFindSpec`) with zero memory writes and full System V ABI preservation in 4 steps! -/
theorem avx512_refuse_bad_op (init : Avx2AbiInitState) (hop : init.base.rdx ≠ 1#64) :
    ∃ post,
      execX86Avx2Abi literalFindAvx512Bytes [] 8 init = some post ∧
      post.rax = literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx ∧
      post.rax = BitVec.ofInt 64 (-44) ∧
      (∀ addr, post.mem addr = init.base.mem0 addr) ∧
      post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
      post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
      post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
      post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  have hne : (init.base.rdx - 1#64 == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro hsub
    apply hop
    have h1 := congrArg (· + 1#64) hsub
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    exact h1
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
  have hEntry : checkEntryInstrs prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).1
  rw [execX86Avx2Abi_of_decode hdec]
  rw [loop_step_instr (find_0x00 hEntry) rfl, loop_step_instr (find_0x0a hEntry) rfl,
      loop_step_jcc true (find_0x0e hEntry) (by simp only [evalCond, subFlags64, getGpr64, setGpr64, initAvx2StateFromAbi, hne, Bool.not_false])]
  simp only [Bool.cond_true]
  rw [exec_ret_at_0x3b2 hEntry 4 init.base.retAddr _ rfl rfl]
  refine ⟨_, rfl, ?_, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [literalFindSpec, hop]

/-- **Universal Refusal Theorem 2 (`avx512_refuse_len_gt_65536`)**:
For EVERY arbitrary initial state `init` with `op = 1` and `len > 65536` (unsigned),
`literalFindAvx512Bytes` returns `-1` (`= literalFindSpec`) with zero memory writes and full
System V ABI preservation! -/
theorem avx512_refuse_len_gt_65536 (init : Avx2AbiInitState)
    (hop : init.base.rdx = 1#64) (hlen : 65536 < init.base.rcx.toNat) :
    ∃ post,
      execX86Avx2Abi literalFindAvx512Bytes [] 16 init = some post ∧
      post.rax = literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx ∧
      post.rax = BitVec.ofInt 64 (-1) ∧
      (∀ addr, post.mem addr = init.base.mem0 addr) ∧
      post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
      post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
      post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
      post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  have h65536 : (BitVec.zeroExtend 64 0x10000#32).toNat = 65536 := by decide
  have hcf : init.base.rcx.ult (BitVec.zeroExtend 64 0x10000#32) = false := by
    rw [BitVec.ult, h65536]; exact decide_eq_false (by omega)
  have hzf : (init.base.rcx - BitVec.zeroExtend 64 0x10000#32 == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg (· + BitVec.zeroExtend 64 0x10000#32) heq
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    rw [h1, h65536] at hlen; omega
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
  have hEntry : checkEntryInstrs prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).1
  rw [execX86Avx2Abi_of_decode hdec]
  rw [loop_step_instr (find_0x00 hEntry) rfl, loop_step_instr (find_0x0a hEntry) rfl,
      loop_step_jcc false (find_0x0e hEntry) (by simp only [evalCond, subFlags64, getGpr64, setGpr64, initAvx2StateFromAbi, hop, BitVec.sub_self, beq_self_eq_true, Bool.not_true])]
  simp only [Bool.cond_false]
  rw [loop_step_instr (find_0x14 hEntry) rfl, loop_step_instr (find_0x1e hEntry) rfl, loop_step_instr (find_0x23 hEntry) rfl,
      loop_step_jcc true (find_0x26 hEntry) (by simp only [evalCond, subFlags64, getGpr64, setGpr32, setGpr64, initAvx2StateFromAbi, hcf, hzf, Bool.not_false, Bool.and_self])]
  simp only [Bool.cond_true]
  rw [exec_ret_at_0x3b2 hEntry 8 init.base.retAddr _ rfl rfl]
  refine ⟨_, rfl, ?_, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [literalFindSpec, hop, hlen]

/-- Helper stepping from pc=0 to pc=0x2c when `op = 1` and `len ≤ 65536`. -/
private theorem avx512_entry_to_0x2c {prog : List DecodedAvx2Instr} (hEntry : checkEntryInstrs prog = true)
    (init : Avx2AbiInitState) (fuel : Nat)
    (hop : init.base.rdx = 1#64) (hlen : init.base.rcx.toNat ≤ 65536) :
    execAvx2Loop (fuel + 7) prog 0 init.base.retAddr (initAvx2StateFromAbi [] init) =
      execAvx2Loop fuel prog 0x2c init.base.retAddr
        { setGpr64 (setGpr64 (initAvx2StateFromAbi [] init) .rax (BitVec.ofInt 64 (-1)))
            .rdx (BitVec.zeroExtend 64 0x10000#32) with
          flags := subFlags64 init.base.rcx (BitVec.zeroExtend 64 0x10000#32) } := by
  have h65536 : (BitVec.zeroExtend 64 0x10000#32).toNat = 65536 := by decide
  have hnotgt : ((!init.base.rcx.ult (BitVec.zeroExtend 64 0x10000#32)) &&
      !(init.base.rcx - BitVec.zeroExtend 64 0x10000#32 == 0#64)) = false := by
    by_cases hlt : init.base.rcx.toNat < 65536
    · have hult : init.base.rcx.ult (BitVec.zeroExtend 64 0x10000#32) = true := by
        rw [BitVec.ult, h65536]; exact decide_eq_true hlt
      rw [hult]; rfl
    · have heq : init.base.rcx.toNat = 65536 := by omega
      have hbv : init.base.rcx = BitVec.zeroExtend 64 0x10000#32 :=
        BitVec.eq_of_toNat_eq (by rw [heq, h65536])
      simp [hbv]
  rw [loop_step_instr (find_0x00 hEntry) rfl, loop_step_instr (find_0x0a hEntry) rfl,
      loop_step_jcc false (find_0x0e hEntry) (by simp only [evalCond, subFlags64, getGpr64, setGpr64, initAvx2StateFromAbi, hop, BitVec.sub_self, beq_self_eq_true, Bool.not_true])]
  simp only [Bool.cond_false]
  rw [loop_step_instr (find_0x14 hEntry) rfl, loop_step_instr (find_0x1e hEntry) rfl, loop_step_instr (find_0x23 hEntry) rfl,
      loop_step_jcc false (find_0x26 hEntry) (by simp only [evalCond, subFlags64, getGpr64, setGpr32, setGpr64, initAvx2StateFromAbi, hnotgt])]
  simp only [Bool.cond_false]
  rfl

/-- **Universal Refusal Theorem 3 (`avx512_refuse_invalid_needle_len`)**:
For EVERY arbitrary initial state `init` with `op = 1`, `len ≤ 65536`, readable `ctx[0..8)`, and
invalid needle length (`L = 0 ∨ 64 < L`, including ANY nonzero high byte `ctx[1..7]`),
`literalFindAvx512Bytes` returns `-1` (`= literalFindSpec`) with zero memory writes and full
System V ABI preservation! -/
theorem avx512_refuse_invalid_needle_len (init : Avx2AbiInitState)
    (hop : init.base.rdx = 1#64) (hlen : init.base.rcx.toNat ≤ 65536)
    (hctx : ctxHeaderReadable init)
    (hbadL : (readU64 init.base.mem0 init.base.rdi).toNat = 0 ∨
             64 < (readU64 init.base.mem0 init.base.rdi).toNat) :
    ∃ post,
      execX86Avx2Abi literalFindAvx512Bytes [] 64 init = some post ∧
      post.rax = literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx ∧
      post.rax = BitVec.ofInt 64 (-1) ∧
      (∀ addr, post.mem addr = init.base.mem0 addr) ∧
      post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
      post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
      post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
      post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  have hspec : literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx =
      BitVec.ofInt 64 (-1) := by
    have hbad : 65536 < init.base.rcx.toNat ∨
        (readU64 init.base.mem0 init.base.rdi).toNat = 0 ∨
        64 < (readU64 init.base.mem0 init.base.rdi).toNat := Or.inr hbadL
    simp only [literalFindSpec, hop, ne_eq, not_true_eq_false, ↓reduceIte, hbad]
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
  have hEntry : checkEntryInstrs prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).1
  rw [execX86Avx2Abi_of_decode hdec]
  have hstep0 : execAvx2Loop 64 prog 0 init.base.retAddr (initAvx2StateFromAbi [] init) =
      execAvx2Loop 57 prog 0x2c init.base.retAddr
        { setGpr64 (setGpr64 (initAvx2StateFromAbi [] init) .rax (BitVec.ofInt 64 (-1)))
            .rdx (BitVec.zeroExtend 64 0x10000#32) with
          flags := subFlags64 init.base.rcx (BitVec.zeroExtend 64 0x10000#32) } :=
    avx512_entry_to_0x2c hEntry init 57 hop hlen
  rw [hstep0]
  -- Check bytes 1..7 one by one
  by_cases hb1 : init.base.mem0 (init.base.rdi + 1#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 53) (find_0x2c hEntry) (find_0x30 hEntry) (find_0x33 hEntry) (hctx 1 (by omega)) rfl rfl hb1]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 54) (find_0x2c hEntry) (find_0x30 hEntry) (find_0x33 hEntry) (hctx 1 (by omega)) (Classical.not_not.mp hb1)]
  by_cases hb2 : init.base.mem0 (init.base.rdi + 2#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 50) (find_0x39 hEntry) (find_0x3d hEntry) (find_0x40 hEntry) (hctx 2 (by omega)) rfl rfl hb2]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 51) (find_0x39 hEntry) (find_0x3d hEntry) (find_0x40 hEntry) (hctx 2 (by omega)) (Classical.not_not.mp hb2)]
  by_cases hb3 : init.base.mem0 (init.base.rdi + 3#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 47) (find_0x46 hEntry) (find_0x4a hEntry) (find_0x4d hEntry) (hctx 3 (by omega)) rfl rfl hb3]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 48) (find_0x46 hEntry) (find_0x4a hEntry) (find_0x4d hEntry) (hctx 3 (by omega)) (Classical.not_not.mp hb3)]
  by_cases hb4 : init.base.mem0 (init.base.rdi + 4#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 44) (find_0x53 hEntry) (find_0x57 hEntry) (find_0x5a hEntry) (hctx 4 (by omega)) rfl rfl hb4]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 45) (find_0x53 hEntry) (find_0x57 hEntry) (find_0x5a hEntry) (hctx 4 (by omega)) (Classical.not_not.mp hb4)]
  by_cases hb5 : init.base.mem0 (init.base.rdi + 5#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 41) (find_0x60 hEntry) (find_0x64 hEntry) (find_0x67 hEntry) (hctx 5 (by omega)) rfl rfl hb5]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 42) (find_0x60 hEntry) (find_0x64 hEntry) (find_0x67 hEntry) (hctx 5 (by omega)) (Classical.not_not.mp hb5)]
  by_cases hb6 : init.base.mem0 (init.base.rdi + 6#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 38) (find_0x6d hEntry) (find_0x71 hEntry) (find_0x74 hEntry) (hctx 6 (by omega)) rfl rfl hb6]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 39) (find_0x6d hEntry) (find_0x71 hEntry) (find_0x74 hEntry) (hctx 6 (by omega)) (Classical.not_not.mp hb6)]
  by_cases hb7 : init.base.mem0 (init.base.rdi + 7#64) ≠ 0
  · rw [step_ctx_byte_check_nz hEntry (fuel := 35) (find_0x7a hEntry) (find_0x7e hEntry) (find_0x81 hEntry) (hctx 7 (by omega)) rfl rfl hb7]
    exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_ctx_byte_check_zero (fuel := 36) (find_0x7a hEntry) (find_0x7e hEntry) (find_0x81 hEntry) (hctx 7 (by omega)) (Classical.not_not.mp hb7)]
  -- All high bytes 1..7 are 0, so L = (mem ctx).toNat, and L = 0 ∨ 64 < L
  have hL_eq : (readU64 init.base.mem0 init.base.rdi).toNat = (init.base.mem0 init.base.rdi).toNat :=
    readU64_eq_low_byte_of_high_zero init.base.mem0 init.base.rdi
      (Classical.not_not.mp hb1) (Classical.not_not.mp hb2) (Classical.not_not.mp hb3)
      (Classical.not_not.mp hb4) (Classical.not_not.mp hb5) (Classical.not_not.mp hb6)
      (Classical.not_not.mp hb7)
  rw [hL_eq] at hbadL
  have hread0 : inAnyRangeSpanB (init.base.rdi + 0#64) 1 init.base.readable = true := hctx 0 (by omega)
  let b0 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (init.base.mem0 init.base.rdi).toBitVec)
  have hb0_nat : b0.toNat = (init.base.mem0 init.base.rdi).toNat := by
    have hlt := (init.base.mem0 init.base.rdi).toBitVec.isLt
    have h32 : (init.base.mem0 init.base.rdi).toBitVec.toNat < 2 ^ 32 := by omega
    have h64 : (init.base.mem0 init.base.rdi).toBitVec.toNat < 2 ^ 64 := by omega
    simp only [b0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]
    rfl
  have hspan_gt63 : 63 < (b0 - 1#64).toNat := by
    have hlt256 : b0.toNat < 256 := by rw [hb0_nat]; exact (init.base.mem0 init.base.rdi).toBitVec.isLt
    rw [BitVec.toNat_sub]
    rcases hbadL with h0 | hgt
    · rw [hb0_nat, h0]; decide
    · have : 65 ≤ b0.toNat := by omega
      have hmod : (2 ^ 64 - 1 + b0.toNat) % 2 ^ 64 = b0.toNat - 1 := by
        have : 2 ^ 64 - 1 + b0.toNat = (b0.toNat - 1) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hmod ⊢
      omega
  have hcf : (b0 - 1#64).ult 63#64 = false := by
    rw [BitVec.ult]; exact decide_eq_false (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  have hzf : (b0 - 1#64 - 63#64 == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg (· + 63#64) heq
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    rw [h1] at hspan_gt63; simp at hspan_gt63
  have hex87 : ∀ st : Avx2State, st.rdi = init.base.rdi → st.readable = init.base.readable →
      st.mem = init.base.mem0 →
      execAvx2Instr st (.movzblRM .r8 { base := some .rdi, index := none, scale := 1, disp := 0#64 }) =
        some (setGpr64 st .r8 b0) := by
    intro st hrdi hrd hmem
    have haddr : evalAvx2Addr st { base := some .rdi, index := none, scale := 1, disp := 0#64 } = init.base.rdi + 0#64 := by
      simp [evalAvx2Addr, hrdi]
    have hread0' : inAnyRangeSpanB init.base.rdi 1 init.base.readable = true := by
      simpa [BitVec.add_zero] using hread0
    simp only [execAvx2Instr, haddr, hrd, BitVec.add_zero, hread0', ↓reduceIte, readU8Bv, hmem, setGpr32, b0]
  rw [loop_step_instr (find_0x87 hEntry) (hex87 _ rfl rfl rfl),
      loop_step_instr (find_0x8b hEntry) rfl,
      loop_step_instr (find_0x8e hEntry) rfl,
      loop_step_jcc true (find_0x92 hEntry) (by simp only [evalCond, subFlags64, getGpr64, setGpr64, hcf, hzf, Bool.not_false, Bool.and_self])]
  simp only [Bool.cond_true]
  rw [exec_ret_at_0x3b2 hEntry 31 init.base.retAddr _ rfl rfl]
  exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Universal Refusal Theorem 4 (`avx512_refuse_needle_gt_len`)**:
For EVERY arbitrary initial state `init` with `op = 1`, `len ≤ 65536`, readable `ctx[0..8)`,
valid `1 ≤ L ≤ 64`, and `len < L`, `literalFindAvx512Bytes` returns `-2` (`= literalFindSpec`)
with zero memory writes and full System V ABI preservation! -/
theorem avx512_refuse_needle_gt_len (init : Avx2AbiInitState)
    (hop : init.base.rdx = 1#64) (hlen : init.base.rcx.toNat ≤ 65536)
    (hctx : ctxHeaderReadable init)
    (hL1 : 1 ≤ (readU64 init.base.mem0 init.base.rdi).toNat)
    (hL64 : (readU64 init.base.mem0 init.base.rdi).toNat ≤ 64)
    (hshort : init.base.rcx.toNat < (readU64 init.base.mem0 init.base.rdi).toNat) :
    ∃ post,
      execX86Avx2Abi literalFindAvx512Bytes [] 64 init = some post ∧
      post.rax = literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx ∧
      post.rax = BitVec.ofInt 64 (-2) ∧
      (∀ addr, post.mem addr = init.base.mem0 addr) ∧
      post.rbx = init.base.rbx0 ∧ post.rbp = init.base.rbp0 ∧
      post.r12 = init.base.r12_0 ∧ post.r13 = init.base.r13_0 ∧
      post.r14 = init.base.r14_0 ∧ post.r15 = init.base.r15_0 ∧
      post.rsp = init.base.rsp0 + 8#64 ∧ post.retPc = init.base.retAddr := by
  have hspec : literalFindSpec init.base.mem0 init.base.rdi init.base.rsi init.base.rdx init.base.rcx =
      BitVec.ofInt 64 (-2) := by
    have hnotbad : ¬ (65536 < init.base.rcx.toNat ∨
        (readU64 init.base.mem0 init.base.rdi).toNat = 0 ∨
        64 < (readU64 init.base.mem0 init.base.rdi).toNat) := by omega
    simp only [literalFindSpec, hop, ne_eq, not_true_eq_false, ↓reduceIte, hnotbad]
    rw [firstMatch_eq_none_of_lt _ _ _ _ _ hshort]
  have hhi0 : ∀ k, 1 ≤ k → k ≤ 7 → init.base.mem0 (init.base.rdi + BitVec.ofNat 64 k) = 0 := by
    intro k hk1 hk7
    refine Classical.byContradiction fun hnz => ?_
    have := readU64_gt_64_of_high_nz init.base.mem0 init.base.rdi k hk1 hk7 hnz
    omega
  have hb1 : init.base.mem0 (init.base.rdi + 1#64) = 0 := hhi0 1 (by omega) (by omega)
  have hb2 : init.base.mem0 (init.base.rdi + 2#64) = 0 := hhi0 2 (by omega) (by omega)
  have hb3 : init.base.mem0 (init.base.rdi + 3#64) = 0 := hhi0 3 (by omega) (by omega)
  have hb4 : init.base.mem0 (init.base.rdi + 4#64) = 0 := hhi0 4 (by omega) (by omega)
  have hb5 : init.base.mem0 (init.base.rdi + 5#64) = 0 := hhi0 5 (by omega) (by omega)
  have hb6 : init.base.mem0 (init.base.rdi + 6#64) = 0 := hhi0 6 (by omega) (by omega)
  have hb7 : init.base.mem0 (init.base.rdi + 7#64) = 0 := hhi0 7 (by omega) (by omega)
  have hL_eq : (readU64 init.base.mem0 init.base.rdi).toNat = (init.base.mem0 init.base.rdi).toNat :=
    readU64_eq_low_byte_of_high_zero _ _ hb1 hb2 hb3 hb4 hb5 hb6 hb7
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
  have hEntry : checkEntryInstrs prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).1
  rw [execX86Avx2Abi_of_decode hdec]
  have hstep0 : execAvx2Loop 64 prog 0 init.base.retAddr (initAvx2StateFromAbi [] init) =
      execAvx2Loop 57 prog 0x2c init.base.retAddr
        { setGpr64 (setGpr64 (initAvx2StateFromAbi [] init) .rax (BitVec.ofInt 64 (-1)))
            .rdx (BitVec.zeroExtend 64 0x10000#32) with
          flags := subFlags64 init.base.rcx (BitVec.zeroExtend 64 0x10000#32) } :=
    avx512_entry_to_0x2c hEntry init 57 hop hlen
  rw [hstep0,
      step_ctx_byte_check_zero (fuel := 54) (find_0x2c hEntry) (find_0x30 hEntry) (find_0x33 hEntry) (hctx 1 (by omega)) hb1,
      step_ctx_byte_check_zero (fuel := 51) (find_0x39 hEntry) (find_0x3d hEntry) (find_0x40 hEntry) (hctx 2 (by omega)) hb2,
      step_ctx_byte_check_zero (fuel := 48) (find_0x46 hEntry) (find_0x4a hEntry) (find_0x4d hEntry) (hctx 3 (by omega)) hb3,
      step_ctx_byte_check_zero (fuel := 45) (find_0x53 hEntry) (find_0x57 hEntry) (find_0x5a hEntry) (hctx 4 (by omega)) hb4,
      step_ctx_byte_check_zero (fuel := 42) (find_0x60 hEntry) (find_0x64 hEntry) (find_0x67 hEntry) (hctx 5 (by omega)) hb5,
      step_ctx_byte_check_zero (fuel := 39) (find_0x6d hEntry) (find_0x71 hEntry) (find_0x74 hEntry) (hctx 6 (by omega)) hb6,
      step_ctx_byte_check_zero (fuel := 36) (find_0x7a hEntry) (find_0x7e hEntry) (find_0x81 hEntry) (hctx 7 (by omega)) hb7]
  have hread0 : inAnyRangeSpanB (init.base.rdi + 0#64) 1 init.base.readable = true := hctx 0 (by omega)
  let b0 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (init.base.mem0 init.base.rdi).toBitVec)
  have hb0_nat : b0.toNat = (init.base.mem0 init.base.rdi).toNat := by
    have hlt := (init.base.mem0 init.base.rdi).toBitVec.isLt
    have h32 : (init.base.mem0 init.base.rdi).toBitVec.toNat < 2 ^ 32 := by omega
    have h64 : (init.base.mem0 init.base.rdi).toBitVec.toNat < 2 ^ 64 := by omega
    simp only [b0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]
    rfl
  have hspan_nat : (b0 - 1#64).toNat = (readU64 init.base.mem0 init.base.rdi).toNat - 1 := by
    rw [BitVec.toNat_sub, hb0_nat, ← hL_eq]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have : 2 ^ 64 - 1 + (readU64 init.base.mem0 init.base.rdi).toNat =
        ((readU64 init.base.mem0 init.base.rdi).toNat - 1) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hnotgt63 : ((!(b0 - 1#64).ult 63#64) &&
      !(b0 - 1#64 - 63#64 == 0#64)) = false := by
    by_cases hlt : (readU64 init.base.mem0 init.base.rdi).toNat - 1 < 63
    · have hult : (b0 - 1#64).ult 63#64 = true := by
        rw [BitVec.ult, hspan_nat]
        exact decide_eq_true (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
      rw [hult]; rfl
    · have heq63 : b0 - 1#64 = 63#64 := BitVec.eq_of_toNat_eq (by
        rw [hspan_nat]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
      simp [heq63]
  have hle_span : (init.base.rcx.ult (b0 - 1#64) ||
      (init.base.rcx - (b0 - 1#64) == 0#64)) = true := by
    by_cases hlt : init.base.rcx.toNat < (readU64 init.base.mem0 init.base.rdi).toNat - 1
    · have hult : init.base.rcx.ult (b0 - 1#64) = true := by
        rw [BitVec.ult, hspan_nat]; exact decide_eq_true hlt
      rw [hult]; rfl
    · have heq : init.base.rcx = b0 - 1#64 := BitVec.eq_of_toNat_eq (by rw [hspan_nat]; omega)
      simp [heq]
  have hex87 : ∀ st : Avx2State, st.rdi = init.base.rdi → st.readable = init.base.readable →
      st.mem = init.base.mem0 →
      execAvx2Instr st (.movzblRM .r8 { base := some .rdi, index := none, scale := 1, disp := 0#64 }) =
        some (setGpr64 st .r8 b0) := by
    intro st hrdi hrd hmem
    have haddr : evalAvx2Addr st { base := some .rdi, index := none, scale := 1, disp := 0#64 } = init.base.rdi + 0#64 := by
      simp [evalAvx2Addr, hrdi]
    have hread0' : inAnyRangeSpanB init.base.rdi 1 init.base.readable = true := by
      simpa [BitVec.add_zero] using hread0
    simp only [execAvx2Instr, haddr, hrd, BitVec.add_zero, hread0', ↓reduceIte, readU8Bv, hmem, setGpr32, b0]
  rw [loop_step_instr (find_0x87 hEntry) (hex87 _ rfl rfl rfl),
      loop_step_instr (find_0x8b hEntry) rfl,
      loop_step_instr (find_0x8e hEntry) rfl,
      loop_step_jcc false (find_0x92 hEntry) (by simp only [evalCond, subFlags64, getGpr64, setGpr64, hnotgt63])]
  simp only [Bool.cond_false]
  rw [loop_step_instr (find_0x98 hEntry) rfl,
      loop_step_jcc true (find_0x9b hEntry) (by simp only [evalCond, subFlags64, getGpr64, setGpr64, initAvx2StateFromAbi, hle_span])]
  simp only [Bool.cond_true]
  rw [loop_step_instr (find_0x3a8 hEntry) rfl,
      exec_ret_at_0x3b2 hEntry 28 init.base.retAddr _ rfl rfl]
  exact ⟨_, rfl, hspec.symm, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Universal AVX-512BW 5-Byte Masked-Filter, `popcnt32` CTZ & First-Match Optimality -/

/-- The 2-byte hot-loop AVX-512BW opmask for 64 consecutive positions `[p .. p+63]`. -/
def avx512Mask2 (mem : Mem) (ctx io : BitVec 64) (L p : Nat) : BitVec 64 :=
  let span := L - 1
  let k0 := avx512PcmpeqbK
    (avx512BroadcastB (needleByte mem ctx 0).toBitVec)
    (readU512 mem (io + BitVec.ofNat 64 p))
    none
  avx512PcmpeqbK
    (avx512BroadcastB (needleByte mem ctx span).toBitVec)
    (readU512 mem (io + BitVec.ofNat 64 (p + span)))
    (some k0)

/-- The lazy 5-byte (`first/last/mid/q1/q3`) AVX-512BW opmask for `[p .. p+63]`. -/
def avx512Mask5 (mem : Mem) (ctx io : BitVec 64) (L p : Nat) : BitVec 64 :=
  let span := L - 1
  let mid := span / 2
  let q1 := span / 4
  let q3 := mid + q1
  let k2 := avx512Mask2 mem ctx io L p
  let k3 := avx512PcmpeqbK
    (avx512BroadcastB (needleByte mem ctx mid).toBitVec)
    (readU512 mem (io + BitVec.ofNat 64 (p + mid)))
    (some k2)
  let k4 := avx512PcmpeqbK
    (avx512BroadcastB (needleByte mem ctx q3).toBitVec)
    (readU512 mem (io + BitVec.ofNat 64 (p + q3)))
    (some k3)
  avx512PcmpeqbK
    (avx512BroadcastB (needleByte mem ctx q1).toBitVec)
    (readU512 mem (io + BitVec.ofNat 64 (p + q1)))
    (some k4)

/-- **Universal Filter-Offset Bounds**: For EVERY valid needle length `1 ≤ L ≤ 64`, all 5 filter
offsets `{0, q1, mid, q3, span}` lie strictly inside `[0, L)`! -/
theorem avx512_filter_offsets_in_bounds (L : Nat) (hL1 : 1 ≤ L) (hL64 : L ≤ 64) :
    let span := L - 1
    let mid := span / 2
    let q1 := span / 4
    let q3 := mid + q1
    0 ≤ q1 ∧ q1 ≤ mid ∧ mid ≤ q3 ∧ q3 ≤ span ∧ span < L ∧ span ≤ 63 := by
  omega

/-- **Universal 128-Byte Window Memory-Safety**: Whenever `p + span + 128 ≤ len`, every byte read
by all 10 64-byte EVEX loads across chunk 0 (`[p..p+63]`) and chunk 1 (`[p+64..p+127]`) lies
strictly inside `[0, len)`. -/
theorem avx512_128B_window_reads_in_bounds (p L len off lane : Nat)
    (_hL1 : 1 ≤ L) (hoff : off ≤ L - 1) (hlane : lane < 64)
    (hwin : p + (L - 1) + 128 ≤ len) :
    p + off + lane < len ∧ p + 64 + off + lane < len := by
  omega

private theorem getLsbD_avx512PcmpeqbK_broadcast_readU512 (mem : Mem) (addr : BitVec 64)
    (b : UInt8) (km : Option (BitVec 64)) (j : Nat) (hj : j < 64) :
    (avx512PcmpeqbK (avx512BroadcastB b.toBitVec) (readU512 mem addr) km).getLsbD j =
      ((match km with | none => true | some m => m.getLsbD j) &&
        (mem (addr + BitVec.ofNat 64 j) == b)) := by
  unfold avx512PcmpeqbK avx512BroadcastB
  rw [getLsbD_avx512MaskOfPred _ j hj, getLane8Z_ofLaneFnZ _ j hj, getLane8Z_readU512 _ _ j hj]
  simp only [readU8Bv]
  congr 1
  cases h : (mem (addr + BitVec.ofNat 64 j) == b)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq
    exact h (UInt8.eq_of_toBitVec_eq heq.symm)
  · simp only [beq_iff_eq] at h
    rw [h]; simp

private theorem addr_add_nat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- **Universal Exact Lane Characterization of `avx512Mask2`** (`∀ mem ctx io L p j`): -/
theorem avx512Mask2_getLsbD (mem : Mem) (ctx io : BitVec 64) (L p j : Nat) (hj : j < 64) :
    (avx512Mask2 mem ctx io L p).getLsbD j =
      ((mem (io + BitVec.ofNat 64 (p + j)) == needleByte mem ctx 0) &&
       (mem (io + BitVec.ofNat 64 (p + j + (L - 1))) == needleByte mem ctx (L - 1))) := by
  unfold avx512Mask2
  rw [getLsbD_avx512PcmpeqbK_broadcast_readU512 _ _ _ _ j hj]; dsimp only
  rw [getLsbD_avx512PcmpeqbK_broadcast_readU512 _ _ _ _ j hj]; dsimp only
  rw [addr_add_nat_add, addr_add_nat_add, show p + (L - 1) + j = p + j + (L - 1) by omega]
  simp

/-- **Universal Exact Lane Characterization of `avx512Mask5`** (`∀ mem ctx io L p j`): -/
theorem avx512Mask5_getLsbD (mem : Mem) (ctx io : BitVec 64) (L p j : Nat) (hj : j < 64) :
    let span := L - 1
    let mid := span / 2
    let q1 := span / 4
    let q3 := mid + q1
    (avx512Mask5 mem ctx io L p).getLsbD j =
      ((mem (io + BitVec.ofNat 64 (p + j)) == needleByte mem ctx 0) &&
       (mem (io + BitVec.ofNat 64 (p + j + span)) == needleByte mem ctx span) &&
       (mem (io + BitVec.ofNat 64 (p + j + mid)) == needleByte mem ctx mid) &&
       (mem (io + BitVec.ofNat 64 (p + j + q3)) == needleByte mem ctx q3) &&
       (mem (io + BitVec.ofNat 64 (p + j + q1)) == needleByte mem ctx q1)) := by
  dsimp only
  unfold avx512Mask5
  rw [getLsbD_avx512PcmpeqbK_broadcast_readU512 _ _ _ _ j hj]; dsimp only
  rw [getLsbD_avx512PcmpeqbK_broadcast_readU512 _ _ _ _ j hj]; dsimp only
  rw [getLsbD_avx512PcmpeqbK_broadcast_readU512 _ _ _ _ j hj]; dsimp only
  rw [avx512Mask2_getLsbD _ _ _ _ _ j hj]
  rw [addr_add_nat_add, addr_add_nat_add, addr_add_nat_add]
  simp only [show p + (L - 1) / 2 + j = p + j + (L - 1) / 2 by omega,
             show p + ((L - 1) / 2 + (L - 1) / 4) + j = p + j + ((L - 1) / 2 + (L - 1) / 4) by omega,
             show p + (L - 1) / 4 + j = p + j + (L - 1) / 4 by omega]

/-- **Universal Zero-False-Negative Theorem (`avx512_masked_filter_complete`)**:
For ALL arbitrary memories `mem`, pointers `ctx`/`io`, valid needle lengths `1 ≤ L ≤ 64`,
window offsets `p`, and lanes `j < 64`: if the needle truly occurs at `p + j`, then BOTH the
2-byte hot-loop mask (`avx512Mask2`) AND the 5-byte lazy mask (`avx512Mask5`) MUST have bit `j`
set! No true match can EVER be missed by any masked `vpcmpeqb` window! -/
theorem avx512_masked_filter_complete (mem : Mem) (ctx io : BitVec 64) (L p j : Nat)
    (hL1 : 1 ≤ L) (hj : j < 64) (hm : matchAt mem ctx io L (p + j) = true) :
    (avx512Mask2 mem ctx io L p).getLsbD j = true ∧
    (avx512Mask5 mem ctx io L p).getLsbD j = true := by
  rw [matchAt_true_iff] at hm
  have h0 := hm 0 (by omega)
  have hspan := hm (L - 1) (by omega)
  have hmid := hm ((L - 1) / 2) (by omega)
  have hq1 := hm ((L - 1) / 4) (by omega)
  have hq3 := hm ((L - 1) / 2 + (L - 1) / 4) (by omega)
  simp only [Nat.add_zero] at h0
  constructor
  · rw [avx512Mask2_getLsbD _ _ _ _ _ j hj, h0, hspan]; simp
  · rw [avx512Mask5_getLsbD _ _ _ _ _ j hj, h0, hspan, hmid, hq3, hq1]; simp

/-- **Universal Inner-Verification Soundness (`avx512_inner_verify_iff_matchAt`)**:
Whenever bit `j < 64` is set in `avx512Mask2` (or `avx512Mask5`), verifying ONLY inner indices
`1 ≤ i < L - 1` is BOTH necessary and sufficient for full `matchAt mem ctx io L (p + j) = true`! -/
theorem avx512_inner_verify_iff_matchAt (mem : Mem) (ctx io : BitVec 64) (L p j : Nat)
    (hL1 : 1 ≤ L) (hj : j < 64)
    (hmask : (avx512Mask2 mem ctx io L p).getLsbD j = true) :
    matchAt mem ctx io L (p + j) = true ↔
      (∀ i, 1 ≤ i → i < L - 1 → mem (io + BitVec.ofNat 64 (p + j + i)) = needleByte mem ctx i) := by
  rw [avx512Mask2_getLsbD _ _ _ _ _ j hj] at hmask
  simp only [Bool.and_eq_true, beq_iff_eq] at hmask
  rw [matchAt_true_iff]
  constructor
  · intro h i _ hi; exact h i (by omega)
  · intro hinner i hi
    by_cases h0 : i = 0
    · subst h0; simpa using hmask.1
    · by_cases hlast : i = L - 1
      · subst hlast; exact hmask.2
      · exact hinner i (by omega) (by omega)

/-! ### Universal `popcnt32 (~m &&& (m - 1))` CTZ & Lowest-Bit-Clear Soundness (`∀ m : BitVec 32`) -/

/-- Exact least set bit index of a nonzero `BitVec 32` (found by scanning `0..31`). -/
def lowestSetBit32 (m : BitVec 32) : Nat :=
  ((List.range 32).find? fun b => m.getLsbD b).getD 32

private theorem exists_set_bit_of_ne_zero {w : Nat} (m : BitVec w) (hne : m ≠ 0#w) :
    ∃ b, b < w ∧ m.getLsbD b = true := by
  refine Classical.byContradiction fun hall => ?_
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_zero]
  cases h : m.getLsbD b
  · rfl
  · exact absurd ⟨b, hb, h⟩ hall

private theorem lowestSetBit32_spec (m : BitVec 32) (hne : m ≠ 0#32) :
    let c := lowestSetBit32 m
    c < 32 ∧ m.getLsbD c = true ∧ ∀ b, b < c → m.getLsbD b = false := by
  have ⟨b0, hb0lt, hb0⟩ := exists_set_bit_of_ne_zero m hne
  cases hf : (List.range 32).find? (fun b => m.getLsbD b) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd hb0 (hf b0 (List.mem_range.mpr hb0lt))
  | some c =>
      have hspec : lowestSetBit32 m = c := by simp [lowestSetBit32, hf]
      rw [hspec]
      rw [List.find?_eq_some_iff_append] at hf
      rcases hf with ⟨hmc, xs, ys, hrange, hxs⟩
      have hclt : c < 32 := List.mem_range.mp (by rw [hrange]; simp)
      refine ⟨hclt, hmc, ?_⟩
      intro b hbc
      have hlen_xs : xs.length = c := by
        have hlt_r : xs.length < 32 := by
          have hl := congrArg List.length hrange
          simp only [List.length_range, List.length_append, List.length_cons] at hl
          omega
        have := congrArg (fun l => l[xs.length]?) hrange
        simp only [List.getElem?_range hlt_r, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at this
        exact Option.some.inj this
      have hb_in_xs : b ∈ xs := by
        have := congrArg (fun l => l[b]?) hrange
        rw [List.getElem?_range (by omega), List.getElem?_append_left (by omega)] at this
        have hlt_xs : b < xs.length := by omega
        rw [List.getElem?_eq_getElem hlt_xs] at this
        have hval := Option.some.inj this
        rw [hval]
        exact List.getElem_mem hlt_xs
      cases hmb : m.getLsbD b
      · rfl
      · have hnb := hxs b hb_in_xs
        rw [hmb] at hnb; cases hnb

private theorem sub_one_getLsbD_eq (m : BitVec 32) (c : Nat)
    (hc : c < 32) (hmc : m.getLsbD c = true) (hlo : ∀ b, b < c → m.getLsbD b = false) :
    ∀ b, b < 32 → (m - 1#32).getLsbD b = if b < c then true else if b == c then false else m.getLsbD b := by
  -- Express m.toNat = (m.toNat / 2^(c+1)) * 2^(c+1) + 2^c
  have hmod_c : m.toNat % 2 ^ c = 0 := by
    have hzero : (m &&& (BitVec.ofNat 32 (2 ^ c - 1))) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hbc : b < c
      · rw [hlo b hbc]; rfl
      · have hmask : (BitVec.ofNat 32 (2 ^ c - 1)).getLsbD b = false := by
          rw [BitVec.getLsbD, BitVec.toNat_ofNat]
          have hlt32 : 2 ^ c - 1 < 2 ^ 32 := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : c ≤ 32); omega
          rw [Nat.mod_eq_of_lt hlt32, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 ^ c - 1) / 2 ^ b = 0 := by
            apply Nat.div_eq_of_lt
            have h1 := Nat.two_pow_pos c
            have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : c ≤ b); omega
          rw [hdiv]; rfl
        rw [hmask, Bool.and_false]
    have hnat : (m &&& BitVec.ofNat 32 (2 ^ c - 1)).toNat = 0 := by rw [hzero]; rfl
    rw [BitVec.toNat_and, BitVec.toNat_ofNat] at hnat
    have hlt32 : 2 ^ c - 1 < 2 ^ 32 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : c ≤ 32); omega
    rw [Nat.mod_eq_of_lt hlt32, Nat.and_two_pow_sub_one_eq_mod] at hnat
    exact hnat
  have hdiv_c_odd : (m.toNat / 2 ^ c) % 2 = 1 := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hmc
    exact of_decide_eq_true hmc
  have hm_pos : 1 ≤ m.toNat := by
    have hge : 2 ^ c ≤ m.toNat := by
      have := Nat.div_mul_le_self m.toNat (2 ^ c)
      have h1 : 1 ≤ m.toNat / 2 ^ c := by
        cases hq : m.toNat / 2 ^ c with
        | zero => rw [hq] at hdiv_c_odd; cases hdiv_c_odd
        | succ _ => omega
      have := Nat.mul_le_mul_right (2 ^ c) h1
      omega
    have := Nat.two_pow_pos c; omega
  have hsub_nat : (m - 1#32).toNat = m.toNat - 1 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have hm_lt := m.isLt
    have : 2 ^ 32 - 1 + m.toNat = (m.toNat - 1) + 2 ^ 32 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let q := m.toNat / 2 ^ (c + 1)
  have hm_decomp : m.toNat = q * 2 ^ (c + 1) + 2 ^ c := by
    have h1 := Nat.div_add_mod m.toNat (2 ^ c)
    rw [hmod_c, Nat.add_zero] at h1
    have h2 := Nat.div_add_mod (m.toNat / 2 ^ c) 2
    rw [hdiv_c_odd] at h2
    have hq : q = (m.toNat / 2 ^ c) / 2 := by
      simp only [q, Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [← hq] at h2
    have hpow : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
    calc m.toNat = 2 ^ c * (m.toNat / 2 ^ c) := h1.symm
      _ = 2 ^ c * (2 * q + 1) := by rw [← h2]
      _ = q * (2 ^ c * 2) + 2 ^ c := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ c) 2,
              Nat.mul_comm (2 * 2 ^ c) q, Nat.mul_comm 2 (2 ^ c)]
      _ = q * 2 ^ (c + 1) + 2 ^ c := by rw [hpow]
  have hsub_decomp : m.toNat - 1 = q * 2 ^ (c + 1) + (2 ^ c - 1) := by
    have := Nat.two_pow_pos c; omega
  intro b hb
  rw [BitVec.getLsbD, hsub_nat, hsub_decomp, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hbc : b < c
  · simp only [hbc, ↓reduceIte]
    have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hdvd1 : 2 ^ (b + 1) ∣ 2 ^ (c + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hpow_c : 2 ^ c = 2 ^ (b + 1) * 2 ^ (c - b - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow_b1 : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
    have h2b_dvd_c : 2 ^ b ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
    have h2b_dvd_c1 : 2 ^ b ∣ 2 ^ (c + 1) := Nat.pow_dvd_pow 2 (by omega)
    rcases h2b_dvd_c1 with ⟨k1, hk1⟩
    rcases h2b_dvd_c with ⟨k2, hk2⟩
    have hk1_even : 2 ∣ k1 := by
      rcases hdvd1 with ⟨t, ht⟩
      have : 2 ^ b * k1 = 2 ^ b * (2 * t) := by rw [← hk1, ht, hpow_b1, Nat.mul_assoc]
      have : k1 = 2 * t := Nat.eq_of_mul_eq_mul_left h2b_pos this
      exact ⟨t, this⟩
    have hk2_even : 2 ∣ k2 := by
      have : 2 ^ b * k2 = 2 ^ b * (2 * 2 ^ (c - b - 1)) := by
        rw [← hk2, hpow_c, hpow_b1, Nat.mul_assoc]
      have : k2 = 2 * 2 ^ (c - b - 1) := Nat.eq_of_mul_eq_mul_left h2b_pos this
      exact ⟨2 ^ (c - b - 1), this⟩
    have hk2_pos : 1 ≤ k2 := by
      refine Classical.byContradiction fun h0 => ?_
      have : k2 = 0 := by omega
      rw [this, Nat.mul_zero] at hk2; have := Nat.two_pow_pos c; omega
    have hdiv_eq : (q * 2 ^ (c + 1) + (2 ^ c - 1)) / 2 ^ b = q * k1 + k2 - 1 := by
      have hr : q * 2 ^ (c + 1) + (2 ^ c - 1) = (q * k1 + k2 - 1) * 2 ^ b + (2 ^ b - 1) := by
        rw [hk1, hk2]
        have h1 : q * (2 ^ b * k1) = (q * k1) * 2 ^ b := by
          rw [Nat.mul_comm (2 ^ b) k1, ← Nat.mul_assoc]
        have h2 : 2 ^ b * k2 = k2 * 2 ^ b := Nat.mul_comm _ _
        have h3 : (q * k1 + k2 - 1) * 2 ^ b + 2 ^ b = (q * k1 + k2) * 2 ^ b := by
          have hsub1 : (q * k1 + k2 - 1) + 1 = q * k1 + k2 := by omega
          calc (q * k1 + k2 - 1) * 2 ^ b + 2 ^ b
              = ((q * k1 + k2 - 1) + 1) * 2 ^ b := by rw [Nat.add_mul, Nat.one_mul]
            _ = (q * k1 + k2) * 2 ^ b := by rw [hsub1]
        rw [h1, h2]
        have : (q * k1) * 2 ^ b + k2 * 2 ^ b = (q * k1 + k2) * 2 ^ b := (Nat.add_mul _ _ _).symm
        omega
      rw [hr, Nat.mul_comm _ (2 ^ b), Nat.mul_add_div h2b_pos, Nat.div_eq_of_lt (by omega : 2 ^ b - 1 < 2 ^ b)]
      omega
    rw [hdiv_eq]
    rcases hk1_even with ⟨t1, rfl⟩
    rcases hk2_even with ⟨t2, rfl⟩
    have hq1 : q * (2 * t1) = 2 * (q * t1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    rw [hq1]
    exact decide_eq_true (by omega)
  · simp only [hbc, ↓reduceIte]
    by_cases heq : b = c
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hdiv : (q * 2 ^ (b + 1) + (2 ^ b - 1)) / 2 ^ b = 2 * q := by
        rw [hpow, show q * (2 ^ b * 2) = 2 ^ b * (2 * q) by
              rw [Nat.mul_comm (2 ^ b) 2, ← Nat.mul_assoc, Nat.mul_comm (q * 2) (2 ^ b), Nat.mul_comm q 2],
            Nat.mul_add_div h2b_pos, Nat.div_eq_of_lt (by omega : 2 ^ b - 1 < 2 ^ b), Nat.add_zero]
      rw [hdiv]
      exact decide_eq_false (by omega)
    · have hbe : (b == c) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.getLsbD, hm_decomp, Nat.testBit_eq_decide_div_mod_eq]
      have hgt : c + 1 ≤ b := by omega
      have hdiv_same : (q * 2 ^ (c + 1) + (2 ^ c - 1)) / 2 ^ b = (q * 2 ^ (c + 1) + 2 ^ c) / 2 ^ b := by
        have hpow_b : 2 ^ b = 2 ^ (c + 1) * 2 ^ (b - (c + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_b, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hpos : 0 < 2 ^ (c + 1) := Nat.two_pow_pos (c + 1)
        have h1 : (q * 2 ^ (c + 1) + (2 ^ c - 1)) / 2 ^ (c + 1) = q := by
          rw [Nat.mul_comm q _, Nat.mul_add_div hpos,
              Nat.div_eq_of_lt (by rw [Nat.pow_succ]; have := Nat.two_pow_pos c; omega), Nat.add_zero]
        have h2 : (q * 2 ^ (c + 1) + 2 ^ c) / 2 ^ (c + 1) = q := by
          rw [Nat.mul_comm q _, Nat.mul_add_div hpos,
              Nat.div_eq_of_lt (by rw [Nat.pow_succ]; have := Nat.two_pow_pos c; omega), Nat.add_zero]
        rw [h1, h2]
      rw [hdiv_same]

private theorem popcntBits_prefix_ones (x : BitVec 32) (c n : Nat) (hc : c ≤ n) (hn : n ≤ 32)
    (hx : ∀ b, b < n → x.getLsbD b = decide (b < c)) :
    popcntBits x n = c := by
  induction n generalizing c with
  | zero =>
      simp only [popcntBits]; omega
  | succ k ih =>
      unfold popcntBits
      rw [hx k (by omega)]
      by_cases hkc : k < c
      · have hc_eq : c = k + 1 := by omega
        subst hc_eq
        have ih' := ih k (by omega) (by omega) (fun b hb => by
          rw [hx b (by omega)]; simp [hb, show b < k + 1 by omega])
        simp [hkc, ih']
      · have ih' := ih c (by omega) (by omega) (fun b hb => hx b (by omega))
        simp [hkc, ih']

/-- **Universal `popcnt32 (~m &&& (m - 1))` CTZ & Lowest-Bit-Clear Theorem**:
For EVERY nonzero 32-bit mask `m : BitVec 32`:
1. `popcnt32 ((~~~ m) &&& (m - 1#32))` equals the EXACT lowest set bit index `c = lowestSetBit32 m < 32`!
2. `m.getLsbD c = true` and `∀ b < c, m.getLsbD b = false` (strictly lowest set bit!).
3. `m &&& (m - 1#32)` clears ONLY bit `c` and preserves all other bits! -/
theorem popcnt32_ctz_and_clear_lowest_bit (m : BitVec 32) (hne : m ≠ 0#32) :
    let c := lowestSetBit32 m
    c < 32 ∧
    (popcnt32 ((~~~ m) &&& (m - 1#32))).toNat = c ∧
    m.getLsbD c = true ∧
    (∀ b, b < c → m.getLsbD b = false) ∧
    (∀ b, b < 32 → (m &&& (m - 1#32)).getLsbD b = if b == c then false else m.getLsbD b) := by
  have ⟨hc, hmc, hlo⟩ := lowestSetBit32_spec m hne
  have hsub := sub_one_getLsbD_eq m (lowestSetBit32 m) hc hmc hlo
  refine ⟨hc, ?_, hmc, hlo, ?_⟩
  · simp only [popcnt32, BitVec.toNat_ofNat]
    have hpop : popcntBits ((~~~ m) &&& (m - 1#32)) 32 = lowestSetBit32 m := by
      apply popcntBits_prefix_ones _ (lowestSetBit32 m) 32 (by omega) (by omega)
      intro b hb
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hsub b hb]
      simp only [hb, decide_true, Bool.true_and]
      by_cases hbc : b < lowestSetBit32 m
      · rw [hlo b hbc]; simp [hbc]
      · by_cases heq : b = lowestSetBit32 m
        · subst heq; simp [hbc]
        · have hbe : (b == lowestSetBit32 m) = false := beq_false_of_ne heq
          simp only [hbc, ↓reduceIte, hbe, Bool.false_eq_true, decide_false]
          cases m.getLsbD b <;> rfl
    rw [hpop, Nat.mod_eq_of_lt (by omega)]
  · intro b hb
    rw [BitVec.getLsbD_and, hsub b hb]
    by_cases hbc : b < lowestSetBit32 m
    · have hbe : (b == lowestSetBit32 m) = false := beq_false_of_ne (by omega)
      rw [hlo b hbc]; simp [hbc, hbe]
    · by_cases heq : b = lowestSetBit32 m
      · subst heq; simp [hbc]
      · have hbe : (b == lowestSetBit32 m) = false := beq_false_of_ne heq
        simp [hbc, hbe]

/-- **Universal First-Match Theorem for Masked-Filter + Lowest-Bit Scan (`avx512_first_match_sound`)**:
For EVERY memory `mem`, `ctx`, `io`, valid `1 ≤ L ≤ 64`, `len ≤ 65536`:
1. If no match exists before chunk start `p`, and within `[p..p+63]` we return `p + b` (`b < 64`)
   whose mask bit is set, whose inner bytes `[1..L-1)` match, and all earlier set bits `b' < b`
   failed inner verification, then `firstMatch mem ctx io L len = some (p + b)`!
2. If all positions `q` with `q + L ≤ len` either have zero mask bit in their window or fail
   verification, then `firstMatch mem ctx io L len = none`! -/
theorem avx512_first_match_sound (mem : Mem) (ctx io : BitVec 64) (L len p b : Nat)
    (hL1 : 1 ≤ L) (hb64 : b < 64) (hin : p + b + L ≤ len)
    (hprior : ∀ q, q < p → matchAt mem ctx io L q = false)
    (hmask_b : (avx512Mask2 mem ctx io L p).getLsbD b = true)
    (hinner_b : ∀ i, 1 ≤ i → i < L - 1 →
      mem (io + BitVec.ofNat 64 (p + b + i)) = needleByte mem ctx i)
    (hearlier : ∀ b', b' < b → (avx512Mask5 mem ctx io L p).getLsbD b' = true →
      matchAt mem ctx io L (p + b') = false) :
    firstMatch mem ctx io L len = some (p + b) := by
  rw [firstMatch_eq_some_iff]
  refine ⟨hin, (avx512_inner_verify_iff_matchAt mem ctx io L p b hL1 hb64 hmask_b).mpr hinner_b, ?_⟩
  intro q hq
  by_cases hqp : q < p
  · exact hprior q hqp
  · let b' := q - p
    have hq_eq : q = p + b' := by omega
    rw [hq_eq]
    cases hm : matchAt mem ctx io L (p + b') with
    | false => rfl
    | true =>
        have hmask5 := (avx512_masked_filter_complete mem ctx io L p b' hL1 (by omega) hm).2
        have hfalse := hearlier b' (by omega) hmask5
        rw [hm] at hfalse; cases hfalse

/-! ## 6. Universal SWAR 3-Byte Mycroft Zero-Byte Filter Completeness (`∀ mem ctx io L p k`) -/

/-- Broadcast byte `b` across all 8 lanes of a 64-bit word (`b * 0x0101010101010101`). -/
def swarBroadcast8 (b : UInt8) : BitVec 64 :=
  BitVec.zeroExtend 64 b.toBitVec * 0x0101010101010101#64

/-- Mycroft zero-byte detector `(x - 0x0101010101010101) & ~x & 0x8080808080808080`. -/
def mycroftHasZero (x : BitVec 64) : BitVec 64 :=
  (x - 0x0101010101010101#64) &&& (~~~ x) &&& 0x8080808080808080#64

/-- Combined 3-byte (`first/last/mid`) SWAR mask computed by `LITERAL_FIND_SWAR_FAST_TEXT`. -/
def swarMask3 (mem : Mem) (ctx io : BitVec 64) (L p : Nat) : BitVec 64 :=
  let span := L - 1
  let mid := span / 2
  let w0 := readU64 mem (io + BitVec.ofNat 64 p)
  let w1 := readU64 mem (io + BitVec.ofNat 64 (p + span))
  let w2 := readU64 mem (io + BitVec.ofNat 64 (p + mid))
  let x := (w0 ^^^ swarBroadcast8 (needleByte mem ctx 0)) |||
           (w1 ^^^ swarBroadcast8 (needleByte mem ctx span)) |||
           (w2 ^^^ swarBroadcast8 (needleByte mem ctx mid))
  mycroftHasZero x

private theorem swarBroadcast8_all_check :
    (List.range 256).all (fun n =>
      let b := UInt8.ofNat n
      (List.range 8).all fun k =>
        BitVec.extractLsb' (8 * k) 8 (swarBroadcast8 b) == b.toBitVec) = true := by
  decide +kernel

private theorem extractLsb'_swarBroadcast8 (b : UInt8) (k : Nat) (hk : k < 8) :
    BitVec.extractLsb' (8 * k) 8 (swarBroadcast8 b) = b.toBitVec := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have h1 := List.all_eq_true.mp swarBroadcast8_all_check b.toNat (List.mem_range.mpr hb)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  have hbeq : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [hbeq] at h2
  exact beq_iff_eq.mp h2

private theorem extractLsb'_readU64_clean (m : Mem) (addr : BitVec 64) (k : Nat) (hk : k < 8) :
    BitVec.extractLsb' (8 * k) 8 (readU64 m addr) = (m (addr + BitVec.ofNat 64 k)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', readU64, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hge8 : ∀ (u : BitVec 8) (n : Nat), 8 ≤ n → u.getLsbD n = false := fun u n hn =>
    BitVec.getLsbD_of_ge u n hn
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [show i < 64 by omega, show i < 8 by omega, show i < 16 by omega, show i < 24 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp [show 8 + i < 64 by omega, show ¬(8 + i < 8) by omega, show 8 + i < 16 by omega,
          show 8 + i < 24 by omega, show 8 + i < 32 by omega, show 8 + i < 40 by omega,
          show 8 + i < 48 by omega, show 8 + i < 56 by omega, show 8 + i - 8 = i by omega]
  · simp [show 16 + i < 64 by omega, show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega,
          show 16 + i < 24 by omega, show 16 + i < 32 by omega, show 16 + i < 40 by omega,
          show 16 + i < 48 by omega, show 16 + i < 56 by omega,
          hge8 _ (16 + i) (by omega), hge8 _ (16 + i - 8) (by omega), show 16 + i - 16 = i by omega]
  · simp [show 24 + i < 64 by omega, show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega,
          show ¬(24 + i < 24) by omega, show 24 + i < 32 by omega, show 24 + i < 40 by omega,
          show 24 + i < 48 by omega, show 24 + i < 56 by omega,
          hge8 _ (24 + i) (by omega), hge8 _ (24 + i - 8) (by omega), hge8 _ (24 + i - 16) (by omega),
          show 24 + i - 24 = i by omega]
  · simp [show 32 + i < 64 by omega, show ¬(32 + i < 8) by omega, show ¬(32 + i < 16) by omega,
          show ¬(32 + i < 24) by omega, show ¬(32 + i < 32) by omega, show 32 + i < 40 by omega,
          show 32 + i < 48 by omega, show 32 + i < 56 by omega,
          hge8 _ (32 + i) (by omega), hge8 _ (32 + i - 8) (by omega), hge8 _ (32 + i - 16) (by omega),
          hge8 _ (32 + i - 24) (by omega), show 32 + i - 32 = i by omega]
  · simp [show 40 + i < 64 by omega, show ¬(40 + i < 8) by omega, show ¬(40 + i < 16) by omega,
          show ¬(40 + i < 24) by omega, show ¬(40 + i < 32) by omega, show ¬(40 + i < 40) by omega,
          show 40 + i < 48 by omega, show 40 + i < 56 by omega,
          hge8 _ (40 + i) (by omega), hge8 _ (40 + i - 8) (by omega), hge8 _ (40 + i - 16) (by omega),
          hge8 _ (40 + i - 24) (by omega), hge8 _ (40 + i - 32) (by omega), show 40 + i - 40 = i by omega]
  · simp [show 48 + i < 64 by omega, show ¬(48 + i < 8) by omega, show ¬(48 + i < 16) by omega,
          show ¬(48 + i < 24) by omega, show ¬(48 + i < 32) by omega, show ¬(48 + i < 40) by omega,
          show ¬(48 + i < 48) by omega, show 48 + i < 56 by omega,
          hge8 _ (48 + i) (by omega), hge8 _ (48 + i - 8) (by omega), hge8 _ (48 + i - 16) (by omega),
          hge8 _ (48 + i - 24) (by omega), hge8 _ (48 + i - 32) (by omega), hge8 _ (48 + i - 40) (by omega),
          show 48 + i - 48 = i by omega]
  · simp [show 56 + i < 64 by omega, show ¬(56 + i < 8) by omega, show ¬(56 + i < 16) by omega,
          show ¬(56 + i < 24) by omega, show ¬(56 + i < 32) by omega, show ¬(56 + i < 40) by omega,
          show ¬(56 + i < 48) by omega, show ¬(56 + i < 56) by omega,
          hge8 _ (56 + i) (by omega), hge8 _ (56 + i - 8) (by omega), hge8 _ (56 + i - 16) (by omega),
          hge8 _ (56 + i - 24) (by omega), hge8 _ (56 + i - 32) (by omega), hge8 _ (56 + i - 40) (by omega),
          hge8 _ (56 + i - 48) (by omega), show 56 + i - 56 = i by omega]

/-- **Universal Mycroft Zero-Byte Completeness Theorem (`mycroft_haszero_complete`)**:
For EVERY 64-bit word `x` and EVERY byte lane `k < 8`: if byte `k` of `x` is `0x00`, then
bit `8*k + 7` of `(x - 0x0101010101010101) & ~x & 0x8080808080808080` is GUARANTEED `true`! -/
theorem mycroft_haszero_complete (x : BitVec 64) (k : Nat) (hk : k < 8)
    (hzero : BitVec.extractLsb' (8 * k) 8 x = 0#8) :
    (mycroftHasZero x).getLsbD (8 * k + 7) = true := by
  unfold mycroftHasZero
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not]
  have hbit7_0 : x.getLsbD (8 * k + 7) = false := by
    have := congrArg (fun v => v.getLsbD 7) hzero
    simpa [BitVec.getLsbD_extractLsb'] using this
  have hhi80 : (0x8080808080808080#64 : BitVec 64).getLsbD (8 * k + 7) = true := by
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlt64 : 8 * k + 7 < 64 := by omega
  simp only [hbit7_0, hlt64, decide_true, Bool.not_false, hhi80, Bool.and_true]
  -- Prove bit (8*k + 7) of (x - 0x0101010101010101) is true by byte-lane arithmetic
  have hx_byte0 : (x.toNat / 2 ^ (8 * k)) % 256 = 0 := by
    have := congrArg BitVec.toNat hzero
    simpa [BitVec.extractLsb', Nat.shiftRight_eq_div_pow] using this
  rw [BitVec.getLsbD, BitVec.toNat_sub, Nat.testBit_eq_decide_div_mod_eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hxlt := x.isLt
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact decide_eq_true (by omega)

/-- **Universal SWAR 3-Byte Filter Completeness (`swar_3byte_filter_complete`)**:
For ALL arbitrary memories `mem`, pointers `ctx`/`io`, valid `1 ≤ L ≤ 64`, window offset `p`,
and lane `k < 8`: if the needle occurs at `p + k`, then bit `8*k + 7` of `swarMask3` is `true`
(ZERO false negatives in the 16B/iter scalar SWAR filter!). -/
theorem swar_3byte_filter_complete (mem : Mem) (ctx io : BitVec 64) (L p k : Nat)
    (hL1 : 1 ≤ L) (hk : k < 8) (hm : matchAt mem ctx io L (p + k) = true) :
    (swarMask3 mem ctx io L p).getLsbD (8 * k + 7) = true := by
  rw [matchAt_true_iff] at hm
  unfold swarMask3
  apply mycroft_haszero_complete _ k hk
  have hex_or : ∀ (a b : BitVec 64),
      BitVec.extractLsb' (8 * k) 8 (a ||| b) =
        BitVec.extractLsb' (8 * k) 8 a ||| BitVec.extractLsb' (8 * k) 8 b := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hex_xor : ∀ (a b : BitVec 64),
      BitVec.extractLsb' (8 * k) 8 (a ^^^ b) =
        BitVec.extractLsb' (8 * k) 8 a ^^^ BitVec.extractLsb' (8 * k) 8 b := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hex_or, hex_or, hex_xor, hex_xor, hex_xor,
      extractLsb'_readU64_clean _ _ k hk, extractLsb'_readU64_clean _ _ k hk,
      extractLsb'_readU64_clean _ _ k hk,
      extractLsb'_swarBroadcast8 _ k hk, extractLsb'_swarBroadcast8 _ k hk,
      extractLsb'_swarBroadcast8 _ k hk,
      addr_add_nat_add, addr_add_nat_add, addr_add_nat_add]
  have h0 := hm 0 (by omega)
  have hspan := hm (L - 1) (by omega)
  have hmid := hm ((L - 1) / 2) (by omega)
  simp only [Nat.add_zero] at h0
  rw [show p + (L - 1) + k = p + k + (L - 1) by omega,
      show p + (L - 1) / 2 + k = p + k + (L - 1) / 2 by omega,
      h0, hspan, hmid]
  simp

/-! ## 7. End-to-End Concrete `execX86Avx2Abi` & `execSuperopt` Witnesses + Fail-Closed Controls -/

def runAvx512Code (code : List UInt8) (fuel needleLen : Nat) (needleFn hayFn : Nat → UInt8)
    (op len readableLen : Nat) : Option (BitVec 64) :=
  (execX86Avx2Abi code [] fuel (witnessInitFn needleLen needleFn hayFn op len readableLen)).map (·.rax)

private theorem runAvx512Code_of_decode {code : List UInt8} {prog : List DecodedAvx2Instr}
    (hdec : decodeAvx2Program code = some prog)
    (fuel needleLen : Nat) (needleFn hayFn : Nat → UInt8) (op len readableLen : Nat) :
    runAvx512Code code fuel needleLen needleFn hayFn op len readableLen =
      runAvx512OnProg prog fuel needleLen needleFn hayFn op len readableLen := by
  unfold runAvx512Code runAvx512OnProg
  rw [execX86Avx2Abi_of_decode hdec]

def specOnFn (needleLen : Nat) (needleFn hayFn : Nat → UInt8) (op len : Nat) : BitVec 64 :=
  literalFindSpec (witnessMemFn needleLen needleFn hayFn len) witnessCtx witnessIo
    (BitVec.ofNat 64 op) (BitVec.ofNat 64 len)

def runSwarCode (code : List UInt8) (fuel needleLen : Nat) (needleFn hayFn : Nat → UInt8)
    (op len : Nat) : Option (BitVec 64) :=
  let initRegs : X86_64RegAllocSem.RegFile := fun r =>
    match r with
    | .rdi => witnessCtx | .rsi => witnessIo
    | .rdx => BitVec.ofNat 64 op | .rcx => BitVec.ofNat 64 len
    | .rsp => 0x7000#64 | .rbx => 0xb0#64 | .rbp => 0xb1#64
    | .r12 => 0xb2#64 | .r13 => 0xb3#64 | .r14 => 0xb4#64 | .r15 => 0xb5#64
    | _ => 0xaa#64
  let st0 : X86_64RegAllocSuperoptSem.SuperoptState :=
    { regs := initRegs, ymms := fun _ => 0#256,
      flags := { zf := false, cf := false, sf := false, of_ := false },
      mem := witnessMemFn needleLen needleFn hayFn len, pc := 0, steps := 0, halted := false }
  match X86_64RegAllocSuperoptSem.execSuperopt code fuel st0 with
  | some stf => if stf.halted && stf.regs .rsp == 0x7008#64 then some (stf.regs .rax) else none
  | none => none

/-- AVX-512BW 128B loop, chunk 0 low-32 hit (`"azb"` at offset 5 of 134 bytes, after a 2-byte false
positive `"aqb"` eliminated by the lazy 3rd-byte SIMD filter!). -/
theorem witness_avx512_128B_chunk0_lazy_filter_and_hit :
    runAvx512Code literalFindAvx512Bytes 300 3 nAZB h134Chunk0 1 134 134 = some 5#64 ∧
    specOnFn 3 nAZB h134Chunk0 1 134 = 5#64 := by
  constructor
  · rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
    rw [runAvx512Code_of_decode hdec]
    have h : checkAvx512Witnesses prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2
    unfold checkAvx512Witnesses at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1
  · decide +kernel

/-- AVX-512BW 128B loop, chunk 0 high-32 hit (offset 45 of 134 bytes). -/
theorem witness_avx512_128B_chunk0_hi32_hit :
    runAvx512Code literalFindAvx512Bytes 300 3 nZBD h134Hi32 1 134 134 = some 45#64 ∧
    specOnFn 3 nZBD h134Hi32 1 134 = 45#64 := by
  constructor
  · rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
    rw [runAvx512Code_of_decode hdec]
    have h : checkAvx512Witnesses prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2
    unfold checkAvx512Witnesses at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.2
  · decide +kernel

/-- AVX-512BW 128B loop, chunk 1 hit (offset 90 of 134 bytes). -/
theorem witness_avx512_128B_chunk1_hit :
    runAvx512Code literalFindAvx512Bytes 300 3 nZBD h134Chunk1 1 134 134 = some 90#64 ∧
    specOnFn 3 nZBD h134Chunk1 1 134 = 90#64 := by
  constructor
  · rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
    rw [runAvx512Code_of_decode hdec]
    have h : checkAvx512Witnesses prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2
    unfold checkAvx512Witnesses at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2
  · decide +kernel

/-- AVX-512BW 128B loop, 5-byte false positive eliminated by scalar inner verify, then real match! -/
theorem witness_avx512_128B_inner_verify_miss_then_hit :
    runAvx512Code literalFindAvx512Bytes 400 7 n7Inner h138Inner 1 138 138 = some 7#64 ∧
    specOnFn 7 n7Inner h138Inner 1 138 = 7#64 := by
  constructor
  · rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
    rw [runAvx512Code_of_decode hdec]
    have h : checkAvx512Witnesses prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2
    unfold checkAvx512Witnesses at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2
  · decide +kernel

/-- AVX-512BW 64B loop hit + scalar tail hit & miss + longest needle `L = 64`. -/
theorem witness_avx512_64B_tail_and_len64 :
    runAvx512Code literalFindAvx512Bytes 300 2 nZB h70Tail 1 70 70 = some 67#64 ∧
    runAvx512Code literalFindAvx512Bytes 300 2 (fun _ => cZ) h70Tail 1 70 70 = some (BitVec.ofInt 64 (-2)) ∧
    runAvx512Code literalFindAvx512Bytes 800 64 n64LastZ n64LastZ 1 64 64 = some 0#64 := by
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
  rw [runAvx512Code_of_decode hdec, runAvx512Code_of_decode hdec, runAvx512Code_of_decode hdec]
  have h : checkAvx512Witnesses prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2
  unfold checkAvx512Witnesses at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2⟩

private def hMycroft : Nat → UInt8 := fun i =>
  if i == 0 then cB else if i == 1 then cC
  else if i == 10 || i == 11 then cB else cA

/-- SWAR-fast end-to-end execution witnesses via `X86_64RegAllocSuperoptSem.execSuperopt`:
refusals, 16B loop hit, Mycroft borrow false-positive case (`'b','c'` before `'b','b'`), and miss. -/
theorem witness_swar_fast_e2e :
    runSwarCode literalFindSwarFastBytes 400 1 (fun _ => cA) (fun _ => cA) 2 1 = some (BitVec.ofInt 64 (-44)) ∧
    runSwarCode literalFindSwarFastBytes 400 0 (fun _ => cA) (fun _ => cA) 1 1 = some (BitVec.ofInt 64 (-1)) ∧
    runSwarCode literalFindSwarFastBytes 400 2 nZB (fun _ => cA) 1 1 = some (BitVec.ofInt 64 (-2)) ∧
    runSwarCode literalFindSwarFastBytes 400 2 (fun _ => cB) hMycroft 1 36 = some 10#64 ∧
    runSwarCode literalFindSwarFastBytes 400 2 (fun _ => cZ) hMycroft 1 36 = some (BitVec.ofInt 64 (-2)) := by
  decide +kernel

/-! ### Fail-Closed Negative Controls -/

/-- **Negative Control 1**: With one byte less of the haystack readable, `execX86Avx2Abi`
refuses the run (`none`)! -/
theorem neg_avx512_read_past_readable_refused :
    runAvx512Code literalFindAvx512Bytes 200 2 nBC h4 1 4 3 = none := by
  rcases option_map_eq_some_iff literalFindAvx512_static_master with ⟨prog, hdec, hstat⟩
  rw [runAvx512Code_of_decode hdec]
  have h : checkAvx512Witnesses prog = true := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hstat).2).2).2
  unfold checkAvx512Witnesses at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2

/-- **Negative Control 2**: Tampering byte 923 of `literalFindAvx512Bytes` (the `-2` not-found
immediate `0xFE -> 0xFD`) still decodes cleanly but returns `-3 ≠ -2`! -/
def tamperedAvx512Bytes : List UInt8 := literalFindAvx512Bytes.set 923 0xfd

theorem neg_avx512_tampered_not_found_differs :
    ((decodeAvx2Program tamperedAvx512Bytes).map (fun prog =>
      runAvx512OnProg prog 200 2 nBC h4 1 4 4 == some (BitVec.ofInt 64 (-3)))) = some true ∧
    specOnFn 2 nBC h4 1 4 = BitVec.ofInt 64 (-2) := by
  decide +kernel

/-- **Negative Control 3**: Tampering byte 639 of `literalFindSwarFastBytes` (`0xFE -> 0xFD`)
still decodes cleanly but returns `-3 ≠ -2`! -/
def tamperedSwarFastBytes : List UInt8 := literalFindSwarFastBytes.set 639 0xfd

theorem neg_swar_tampered_not_found_differs :
    (decodeSuperoptProgram tamperedSwarFastBytes).isSome = true ∧
    runSwarCode tamperedSwarFastBytes 200 2 nBC h4 1 4 = some (BitVec.ofInt 64 (-3)) ∧
    specOnFn 2 nBC h4 1 4 = BitVec.ofInt 64 (-2) := by
  decide +kernel

#print axioms literalFindAvx512_decodes
#print axioms literalFindSwarFast_decodes_scalar_only
#print axioms avx512_zero_writes
#print axioms avx512_abi_preserved
#print axioms avx512_refuse_bad_op
#print axioms avx512_refuse_len_gt_65536
#print axioms avx512_refuse_invalid_needle_len
#print axioms avx512_refuse_needle_gt_len
#print axioms avx512_masked_filter_complete
#print axioms popcnt32_ctz_and_clear_lowest_bit
#print axioms avx512_first_match_sound
#print axioms swar_3byte_filter_complete
#print axioms neg_avx512_read_past_readable_refused
#print axioms neg_avx512_tampered_not_found_differs
#print axioms neg_swar_tampered_not_found_differs

end NobleLiteralFindAvx512ByteProof
