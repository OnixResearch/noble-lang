import NobleLitFindComplete

/-!
# Functional Correctness & End-to-End Native First-Match Proof for `literal_find`

This module proves that `kernels/search/literal_find.nssa` (`NobleLitFindSource.source`) and its
exact `1,026 B` regalloc-lowered native x86-64 image (`NobleLitFindBytes.image`) compute the exact
first-match substring search specification for **every** valid call:

1. **Pure Mathematical Specification** (`firstMatchIndex`, `firstMatchOption`, `litFindAbiSpec`):
   - `firstMatchIndex needle haystack`: smallest index `i` with `i + needle.length ≤ haystack.length`
     and `∀ j < needle.length, haystack[i + j] = needle[j]`, or `haystack.length` when no match
     exists, together with its exact minimality and iff characterizations.
   - `litFindAbiSpec ctx haystack op`: returns `-44` if `op ≠ 1#64`, `-1` if
     `haystack.length > 65536 ∨ nlen < 1 ∨ nlen > 64`, `BitVec.ofNat 64 i` if `firstMatchOption`
     returns `some i`, and `-2` if `firstMatchOption` returns `none`.
2. **Algebraic Proof of the 8-Byte SWAR Zero-Byte Filter**:
   - Proves that `(((x &&& lo7) + lo7) ||| x ||| lo7) ^^^ all` has **zero inter-byte carry** across
     all 8 byte lanes and sets bit `8 * k + 7` iff byte lane `k` of `x` is zero (and clears all
     non-MSB bits).
3. **Universal Source-Level Correctness** (`lit_find_source_first_match`):
   - Proves `evalSWBreakProg NobleLitFindSource.source [] ...` computes `litFindAbiSpec` for every
     valid call (`ctx.size = 72`, `(regs .rcx).toNat = hay.size`, arbitrary `op`, arbitrary `len`,
     arbitrary `nlen`, arbitrary needle and haystack bytes, covering both search and refusal paths).
4. **End-to-End Native x86-64 Correctness** (`lit_find_first_match_native_run`):
   - Joins directly with `NobleLitFindComplete.find_run` for the exact `1,026 B` native x86-64
     image: strict image binding, halting within `insnBound`, restored callee-saved registers and
     `rsp`, preserved read-only `ctx` and `hay` buffers, and `u.r .rax = litFindAbiSpec ...`.
5. **Constructive Non-Vacuity Witnesses & Refusal Controls**:
   - Concrete valid calls (`valid layout (call ...) = true`) exercising the SWAR loop hit, SWAR
     false-candidate rejection + subsequent hit, scalar tail hit, not-found (`-2`), and all
     refusal controls (`op ≠ 1` → `-44`, `nlen = 0` → `-1`, `nlen = 65` → `-1`, `len = 65537` → `-1`).
-/

set_option autoImplicit false

namespace NobleSearch.LiteralFind.FirstMatch

open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative NobleNative.Refine
open NobleSearch.LiteralFind
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl evalSWBreakProg)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World)
open NobleMemSem (readU64 readU8Bv)

/-! ## 1. Pure Mathematical First-Match Specification -/

/-- Pure mathematical predicate: `needle` occurs byte-for-byte in `haystack` starting at `i`. -/
def litFindMatchAt (needle haystack : List UInt8) (i : Nat) : Prop :=
  ∃ (hlen : i + needle.length ≤ haystack.length),
    ∀ j (hj : j < needle.length), haystack[i + j]'(by omega) = needle[j]

/-- Decidable boolean form of `litFindMatchAt`. -/
def litFindMatchAtBool (needle haystack : List UInt8) (i : Nat) : Bool :=
  decide (i + needle.length ≤ haystack.length) &&
  (List.range needle.length).all fun j =>
    haystack.getD (i + j) 0 == needle.getD j 0

theorem litFindMatchAtBool_eq_true_iff (needle haystack : List UInt8) (i : Nat) :
    litFindMatchAtBool needle haystack i = true ↔ litFindMatchAt needle haystack i := by
  unfold litFindMatchAtBool litFindMatchAt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun j hj => ?_⟩
    have h := hall j hj
    have h1 : haystack.getD (i + j) 0 = haystack[i + j]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i + j < haystack.length)]
    have h2 : needle.getD j 0 = needle[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [← h1, ← h2]
    exact h
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun j hj => ?_⟩
    have h := hall j hj
    have h1 : haystack.getD (i + j) 0 = haystack[i + j]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i + j < haystack.length)]
    have h2 : needle.getD j 0 = needle[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [h1, h2]
    exact h

theorem litFindMatchAtBool_eq_false_iff (needle haystack : List UInt8) (i : Nat) :
    litFindMatchAtBool needle haystack i = false ↔ ¬ litFindMatchAt needle haystack i := by
  rw [← litFindMatchAtBool_eq_true_iff]
  cases litFindMatchAtBool needle haystack i <;> simp

/-- Linear scan from `start` over `rem` consecutive candidate positions. -/
def litFindFirstMatchAux (needle haystack : List UInt8) : Nat → Nat → Nat
  | _, 0 => haystack.length
  | start, rem + 1 =>
    if litFindMatchAtBool needle haystack start then start
    else litFindFirstMatchAux needle haystack (start + 1) rem

/-- Smallest `i` with `i + needle.length ≤ haystack.length` and
`∀ j < needle.length, haystack[i + j] = needle[j]`, or `haystack.length` when no match exists. -/
def firstMatchIndex (needle haystack : List UInt8) : Nat :=
  if needle.length ≤ haystack.length then
    litFindFirstMatchAux needle haystack 0 (haystack.length + 1 - needle.length)
  else
    haystack.length

/-- Option view of `firstMatchIndex`: `some i` when a match exists (`i < haystack.length`),
`none` otherwise. -/
def firstMatchOption (needle haystack : List UInt8) : Option Nat :=
  let idx := firstMatchIndex needle haystack
  if idx < haystack.length then some idx else none

private theorem litFindFirstMatchAux_spec (needle haystack : List UInt8) :
    ∀ rem start,
      start + rem ≤ haystack.length + 1 →
      (1 ≤ needle.length →
        let idx := litFindFirstMatchAux needle haystack start rem
        (idx < haystack.length ∧ start ≤ idx ∧ idx < start + rem ∧
          litFindMatchAt needle haystack idx ∧
          ∀ k, start ≤ k → k < idx → ¬ litFindMatchAt needle haystack k) ∨
        (idx = haystack.length ∧
          ∀ k, start ≤ k → k < start + rem → ¬ litFindMatchAt needle haystack k))
  | 0, start, _, _ => Or.inr ⟨rfl, fun _ h1 h2 => by omega⟩
  | rem + 1, start, hbound, hne => by
    unfold litFindFirstMatchAux
    cases hm : litFindMatchAtBool needle haystack start with
    | true =>
      simp only [↓reduceIte]
      have hmatch := (litFindMatchAtBool_eq_true_iff needle haystack start).mp hm
      left
      refine ⟨by have := hmatch.1; omega, Nat.le_refl _, by omega, hmatch, fun k h1 h2 => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnomatch := (litFindMatchAtBool_eq_false_iff needle haystack start).mp hm
      rcases litFindFirstMatchAux_spec needle haystack rem (start + 1) (by omega) hne with
        ⟨hlt, hge, hup, hmatch, hmin⟩ | ⟨heq, hnone⟩
      · left
        refine ⟨hlt, by omega, by omega, hmatch, fun k hk1 hk2 => ?_⟩
        by_cases hks : k = start
        · subst hks; exact hnomatch
        · exact hmin k (by omega) hk2
      · right
        refine ⟨heq, fun k hk1 hk2 => ?_⟩
        by_cases hks : k = start
        · subst hks; exact hnomatch
        · exact hnone k (by omega) (by omega)

theorem firstMatchIndex_le (needle haystack : List UInt8) (hne : 1 ≤ needle.length) :
    firstMatchIndex needle haystack ≤ haystack.length := by
  unfold firstMatchIndex
  split
  · rename_i hle
    rcases litFindFirstMatchAux_spec needle haystack (haystack.length + 1 - needle.length) 0
      (by omega) hne with ⟨hlt, _, _, _, _⟩ | ⟨heq, _⟩
    · omega
    · omega
  · exact Nat.le_refl _

/-- Exact characterizing theorem for `firstMatchIndex`:
- If `firstMatchIndex needle haystack < haystack.length`, it is a valid match and strictly minimal.
- If `firstMatchIndex needle haystack = haystack.length`, no match exists anywhere in `haystack`. -/
theorem firstMatchIndex_spec (needle haystack : List UInt8) (hne : 1 ≤ needle.length) :
    (firstMatchIndex needle haystack < haystack.length ∧
      litFindMatchAt needle haystack (firstMatchIndex needle haystack) ∧
      ∀ k < firstMatchIndex needle haystack, ¬ litFindMatchAt needle haystack k) ∨
    (firstMatchIndex needle haystack = haystack.length ∧
      ∀ k, ¬ litFindMatchAt needle haystack k) := by
  unfold firstMatchIndex
  split
  · rename_i hle
    rcases litFindFirstMatchAux_spec needle haystack (haystack.length + 1 - needle.length) 0
      (by omega) hne with ⟨hlt, _, _, hmatch, hmin⟩ | ⟨heq, hnone⟩
    · left
      exact ⟨hlt, hmatch, fun k hk => hmin k (Nat.zero_le _) hk⟩
    · right
      refine ⟨heq, fun k hk => ?_⟩
      have hklt : k < 0 + (haystack.length + 1 - needle.length) := by have := hk.1; omega
      exact hnone k (Nat.zero_le _) hklt hk
  · rename_i hgt
    right
    exact ⟨rfl, fun k hk => by have := hk.1; omega⟩

theorem firstMatchIndex_lt_iff (needle haystack : List UInt8) (hne : 1 ≤ needle.length) :
    firstMatchIndex needle haystack < haystack.length ↔ ∃ i, litFindMatchAt needle haystack i := by
  rcases firstMatchIndex_spec needle haystack hne with ⟨hlt, hmatch, _⟩ | ⟨heq, hnone⟩
  · exact ⟨fun _ => ⟨_, hmatch⟩, fun _ => hlt⟩
  · constructor
    · intro hlt; omega
    · rintro ⟨i, hi⟩; exact False.elim (hnone i hi)

theorem firstMatchIndex_eq_of_minimal {needle haystack : List UInt8} {i : Nat}
    (hne : 1 ≤ needle.length) (hmatch : litFindMatchAt needle haystack i)
    (hmin : ∀ k < i, ¬ litFindMatchAt needle haystack k) :
    firstMatchIndex needle haystack = i := by
  rcases firstMatchIndex_spec needle haystack hne with ⟨_, hmatch', hmin'⟩ | ⟨_, hnone⟩
  · by_cases hlt : firstMatchIndex needle haystack < i
    · exact False.elim (hmin _ hlt hmatch')
    · by_cases hgt : i < firstMatchIndex needle haystack
      · exact False.elim (hmin' i hgt hmatch)
      · omega
  · exact False.elim (hnone i hmatch)

theorem firstMatchIndex_eq_length_of_none {needle haystack : List UInt8}
    (hne : 1 ≤ needle.length) (hnone : ∀ k, ¬ litFindMatchAt needle haystack k) :
    firstMatchIndex needle haystack = haystack.length := by
  rcases firstMatchIndex_spec needle haystack hne with ⟨_, hmatch, _⟩ | ⟨heq, _⟩
  · exact False.elim (hnone _ hmatch)
  · exact heq

theorem firstMatchOption_eq_some_iff {needle haystack : List UInt8} {i : Nat}
    (hne : 1 ≤ needle.length) :
    firstMatchOption needle haystack = some i ↔
      litFindMatchAt needle haystack i ∧ ∀ k < i, ¬ litFindMatchAt needle haystack k := by
  unfold firstMatchOption
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i hlt
      injection h with hi
      subst hi
      rcases firstMatchIndex_spec needle haystack hne with ⟨_, hm, hmin⟩ | ⟨heq, _⟩
      · exact ⟨hm, hmin⟩
      · omega
    · cases h
  · rintro ⟨hm, hmin⟩
    have heq := firstMatchIndex_eq_of_minimal hne hm hmin
    have hlt : i < haystack.length := by have := hm.1; omega
    simp [heq, hlt]

theorem firstMatchOption_eq_none_iff {needle haystack : List UInt8}
    (hne : 1 ≤ needle.length) :
    firstMatchOption needle haystack = none ↔ ∀ k, ¬ litFindMatchAt needle haystack k := by
  unfold firstMatchOption
  dsimp only
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hge
      rcases firstMatchIndex_spec needle haystack hne with ⟨hlt, _, _⟩ | ⟨_, hnone⟩
      · omega
      · exact hnone
  · intro hnone
    have heq := firstMatchIndex_eq_length_of_none hne hnone
    simp [heq]

/-- Little-endian 64-bit unsigned integer decoded from the first 8 bytes of `ctx`. -/
def litFindReadU64Le (bs : List UInt8) : BitVec 64 :=
  let b (i : Nat) : BitVec 64 := BitVec.zeroExtend 64 (bs.getD i 0).toBitVec
  b 0 ||| (b 1 <<< 8#64) ||| (b 2 <<< 16#64) ||| (b 3 <<< 24#64) |||
  (b 4 <<< 32#64) ||| (b 5 <<< 40#64) ||| (b 6 <<< 48#64) ||| (b 7 <<< 56#64)

/-- Needle bytes stored at `ctx[8 .. 8 + nlen)`. -/
def litFindNeedle (ctx : List UInt8) : List UInt8 :=
  (ctx.drop 8).take (litFindReadU64Le ctx).toNat

theorem litFindNeedle_length {ctx : List UInt8} (hctx : ctx.length = 72)
    (hN : (litFindReadU64Le ctx).toNat ≤ 64) :
    (litFindNeedle ctx).length = (litFindReadU64Le ctx).toNat := by
  simp only [litFindNeedle, List.length_take, List.length_drop, hctx]
  omega

theorem litFindNeedle_getElem {ctx : List UInt8} (hctx : ctx.length = 72)
    (hN : (litFindReadU64Le ctx).toNat ≤ 64) {j : Nat} (hj : j < (litFindNeedle ctx).length) :
    (litFindNeedle ctx)[j]'hj = ctx[8 + j]'(by rw [litFindNeedle_length hctx hN] at hj; omega) := by
  simp [litFindNeedle]

/-- Exact ABI return mapping matching `kernels/search/literal_find.nssa`:
- `-44` (`0xffffffffffffffd4#64`) if `op ≠ 1#64`
- `-1` (`0xffffffffffffffff#64`) if `haystack.length > 65536 ∨ nlen < 1 ∨ nlen > 64`
- `BitVec.ofNat 64 i` if `firstMatchOption (litFindNeedle ctx) haystack = some i`
- `-2` (`0xfffffffffffffffe#64`) if `firstMatchOption (litFindNeedle ctx) haystack = none`. -/
def litFindAbiSpec (ctx haystack : List UInt8) (op : BitVec 64) : BitVec 64 :=
  if op ≠ 1#64 then
    BitVec.ofInt 64 (-44)
  else
    let nlen := (litFindReadU64Le ctx).toNat
    if haystack.length > 65536 ∨ nlen < 1 ∨ nlen > 64 then
      BitVec.ofInt 64 (-1)
    else
      match firstMatchOption (litFindNeedle ctx) haystack with
      | some i => BitVec.ofNat 64 i
      | none => BitVec.ofInt 64 (-2)

/-! ## 2. Algebraic Proof of the 8-Byte SWAR Zero-Byte Filter -/

def litFindSwarOnes : W := 0x0101010101010101#64
def litFindSwarLo7 : W := 0x7f7f7f7f7f7f7f7f#64
def litFindSwarAll : W := 0xffffffffffffffff#64

/-- Broadcast an 8-bit value across all 8 byte lanes via `0x0101010101010101`. -/
def litFindBroadcast (b : UInt8) : W :=
  BitVec.zeroExtend 64 b.toBitVec * litFindSwarOnes

/-- Exact 8-byte SWAR zero-byte detector used by `kernels/search/literal_find.nssa`. -/
def litFindSwarZeroMask (x : W) : W :=
  ((((x &&& litFindSwarLo7) + litFindSwarLo7) ||| x) ||| litFindSwarLo7) ^^^ litFindSwarAll

/-- Byte lane `k` (`0 ≤ k < 8`) of a 64-bit word as a `Nat < 256`. -/
def litFindByteNat (x : W) (k : Nat) : Nat :=
  (x.toNat / 2 ^ (8 * k)) % 256

private theorem litFindByteNat_lt (x : W) (k : Nat) : litFindByteNat x k < 256 :=
  Nat.mod_lt _ (by decide)

private theorem litFind_nat_testBit_of_byte (n k j : Nat) (hj : j < 8) :
    n.testBit (8 * k + j) = ((n / 2 ^ (8 * k)) % 256).testBit j := by
  change n.testBit (8 * k + j) = ((n / 2 ^ (8 * k)) % 2 ^ 8).testBit j
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow,
    Nat.add_comm]

private theorem litFind_nat_testBit_msb7 (n k : Nat) :
    n.testBit (8 * k + 7) = decide (128 ≤ (n / 2 ^ (8 * k)) % 256) := by
  rw [litFind_nat_testBit_of_byte n k 7 (by decide)]
  let m := (n / 2 ^ (8 * k)) % 256
  change m.testBit 7 = decide (128 ≤ m)
  have hlt : m < 256 := Nat.mod_lt _ (by decide)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : 128 ≤ m
  · have hd : m / 2 ^ 7 = 1 := by omega
    rw [hd]; simp [h]
  · have hd : m / 2 ^ 7 = 0 := by omega
    rw [hd]; simp [h]

private theorem litFind_lo7_byte (k : Nat) (hk : k < 8) :
    litFindByteNat litFindSwarLo7 k = 127 := by
  unfold litFindByteNat litFindSwarLo7
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem litFind_lo7_bit_low (k j : Nat) (hk : k < 8) (hj : j < 7) :
    litFindSwarLo7.getLsbD (8 * k + j) = true := by
  rw [← BitVec.testBit_toNat, litFind_nat_testBit_of_byte _ k j (by omega)]
  have hb : (litFindSwarLo7.toNat / 2 ^ (8 * k)) % 256 = 127 := litFind_lo7_byte k hk
  rw [hb]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem litFind_lo7_bit_msb (k : Nat) (hk : k < 8) :
    litFindSwarLo7.getLsbD (8 * k + 7) = false := by
  rw [← BitVec.testBit_toNat, litFind_nat_testBit_msb7]
  have hb : (litFindSwarLo7.toNat / 2 ^ (8 * k)) % 256 = 127 := litFind_lo7_byte k hk
  rw [hb]
  decide

private theorem litFind_and_lo7_byte (x : W) (k : Nat) (hk : k < 8) :
    litFindByteNat (x &&& litFindSwarLo7) k = litFindByteNat x k % 128 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj8 : j < 8
  · unfold litFindByteNat
    rw [← litFind_nat_testBit_of_byte _ k j hj8, BitVec.testBit_toNat, BitVec.getLsbD_and]
    change (x.getLsbD (8 * k + j) && litFindSwarLo7.getLsbD (8 * k + j)) =
      ((x.toNat / 2 ^ (8 * k)) % 256 % 2 ^ 7).testBit j
    by_cases hj7 : j < 7
    · rw [litFind_lo7_bit_low k j hk hj7, Bool.and_true, ← BitVec.testBit_toNat,
        litFind_nat_testBit_of_byte _ k j hj8, Nat.testBit_mod_two_pow,
        decide_eq_true hj7, Bool.true_and]
    · have hj_eq : j = 7 := by omega
      subst hj_eq
      rw [litFind_lo7_bit_msb k hk, Bool.and_false, Nat.testBit_mod_two_pow]
      simp
  · have h1 : litFindByteNat (x &&& litFindSwarLo7) k < 2 ^ j := by
      have := litFindByteNat_lt (x &&& litFindSwarLo7) k
      have : 256 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ j by omega)
        simpa using this
      omega
    have h2 : litFindByteNat x k % 128 < 2 ^ j := by
      have : litFindByteNat x k % 128 < 128 := Nat.mod_lt _ (by decide)
      have : 256 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ j by omega)
        simpa using this
      omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem litFind_mod_split (n k : Nat) :
    n % 2 ^ (8 * (k + 1)) = n % 2 ^ (8 * k) + ((n / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) := by
  have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
    rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
  have hpos : 0 < 2 ^ (8 * k) := Nat.pow_pos (by decide)
  let p := 2 ^ (8 * k)
  change n % 2 ^ (8 * (k + 1)) = n % p + ((n / p) % 256) * p
  have h1 : n = (n / p) * p + n % p := by
    have := Nat.div_add_mod n p; rw [Nat.mul_comm] at this; omega
  have h2 : n / p = (n / p / 256) * 256 + (n / p) % 256 := by
    have := Nat.div_add_mod (n / p) 256; rw [Nat.mul_comm] at this; omega
  have hlt : n % p + ((n / p) % 256) * p < p * 256 := by
    have hr1 : n % p < p := Nat.mod_lt n hpos
    have hr2 : (n / p) % 256 ≤ 255 := by have := Nat.mod_lt (n / p) (by decide : 0 < 256); omega
    have hmul : ((n / p) % 256) * p ≤ 255 * p := Nat.mul_le_mul_right p hr2
    omega
  have hdecomp : n = (n % p + ((n / p) % 256) * p) + (p * 256) * (n / p / 256) := by
    have h3 : (n / p) * p = ((n / p / 256) * 256) * p + ((n / p) % 256) * p := by
      have htmp := congrArg (· * p) h2
      rw [Nat.add_mul] at htmp
      exact htmp
    have h4 : ((n / p / 256) * 256) * p = (p * 256) * (n / p / 256) := by
      rw [Nat.mul_assoc, Nat.mul_comm 256 p, Nat.mul_comm (n / p / 256) (p * 256)]
    omega
  rw [hpow]
  change n % (p * 256) = n % p + ((n / p) % 256) * p
  calc
    n % (p * 256) = (n % p + ((n / p) % 256) * p + (p * 256) * (n / p / 256)) % (p * 256) :=
      congrArg (· % (p * 256)) hdecomp
    _ = (n % p + ((n / p) % 256) * p) % (p * 256) := Nat.add_mul_mod_self_left _ _ _
    _ = n % p + ((n / p) % 256) * p := Nat.mod_eq_of_lt hlt

/-- Zero inter-byte carry lemma: if every byte lane `j < m` of `a` and `b` sums to `< 256`,
then the low `m` bytes of `a` and `b` sum to strictly less than `2 ^ (8 * m)`. -/
theorem litFind_no_interbyte_carry (a b : Nat) :
    ∀ m, (∀ j < m, (a / 2 ^ (8 * j)) % 256 + (b / 2 ^ (8 * j)) % 256 < 256) →
      a % 2 ^ (8 * m) + b % 2 ^ (8 * m) < 2 ^ (8 * m)
  | 0, _ => by simp [Nat.mod_one]
  | m + 1, hall => by
    have ih := litFind_no_interbyte_carry a b m (fun j hj => hall j (by omega))
    have hm := hall m (by omega)
    rw [litFind_mod_split a m, litFind_mod_split b m]
    have hpow : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by
      rw [show 8 * (m + 1) = 8 * m + 8 by omega, Nat.pow_add]
    rw [hpow]
    have hsum : ((a / 2 ^ (8 * m)) % 256 + (b / 2 ^ (8 * m)) % 256) * 2 ^ (8 * m) ≤
        255 * 2 ^ (8 * m) := Nat.mul_le_mul_right _ (by omega)
    have hmul : ((a / 2 ^ (8 * m)) % 256) * 2 ^ (8 * m) +
        ((b / 2 ^ (8 * m)) % 256) * 2 ^ (8 * m) =
        ((a / 2 ^ (8 * m)) % 256 + (b / 2 ^ (8 * m)) % 256) * 2 ^ (8 * m) :=
      (Nat.add_mul _ _ _).symm
    omega

private theorem litFind_add_byte_no_carry (a b k : Nat)
    (hcarry : a % 2 ^ (8 * k) + b % 2 ^ (8 * k) < 2 ^ (8 * k))
    (hlane : (a / 2 ^ (8 * k)) % 256 + (b / 2 ^ (8 * k)) % 256 < 256) :
    ((a + b) / 2 ^ (8 * k)) % 256 = (a / 2 ^ (8 * k)) % 256 + (b / 2 ^ (8 * k)) % 256 := by
  have hpos : 0 < 2 ^ (8 * k) := Nat.pow_pos (by decide)
  have ha : a = (a / 2 ^ (8 * k)) * 2 ^ (8 * k) + a % 2 ^ (8 * k) := by
    have := Nat.div_add_mod a (2 ^ (8 * k)); rw [Nat.mul_comm] at this; omega
  have hb : b = (b / 2 ^ (8 * k)) * 2 ^ (8 * k) + b % 2 ^ (8 * k) := by
    have := Nat.div_add_mod b (2 ^ (8 * k)); rw [Nat.mul_comm] at this; omega
  have hab : a + b = (a % 2 ^ (8 * k) + b % 2 ^ (8 * k)) +
      (2 ^ (8 * k)) * (a / 2 ^ (8 * k) + b / 2 ^ (8 * k)) := by
    rw [Nat.mul_add, Nat.mul_comm (2 ^ (8 * k)) (a / 2 ^ (8 * k)),
      Nat.mul_comm (2 ^ (8 * k)) (b / 2 ^ (8 * k))]
    omega
  have hdiv : (a + b) / 2 ^ (8 * k) = a / 2 ^ (8 * k) + b / 2 ^ (8 * k) := by
    rw [hab, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hcarry, Nat.zero_add]
  rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt hlane]

/-- Algebraic correctness of `(x &&& lo7) + lo7`: zero inter-byte carry across all 8 lanes and
zero 64-bit wraparound. -/
theorem litFind_swar_add_no_carry (x : W) :
    ((x &&& litFindSwarLo7).toNat + litFindSwarLo7.toNat < 2 ^ 64) ∧
    ∀ k < 8, litFindByteNat ((x &&& litFindSwarLo7) + litFindSwarLo7) k =
      litFindByteNat x k % 128 + 127 := by
  have hlane : ∀ j < 8,
      ((x &&& litFindSwarLo7).toNat / 2 ^ (8 * j)) % 256 +
      (litFindSwarLo7.toNat / 2 ^ (8 * j)) % 256 < 256 := by
    intro j hj
    have h1 : ((x &&& litFindSwarLo7).toNat / 2 ^ (8 * j)) % 256 = litFindByteNat x j % 128 :=
      litFind_and_lo7_byte x j hj
    have h2 : (litFindSwarLo7.toNat / 2 ^ (8 * j)) % 256 = 127 := litFind_lo7_byte j hj
    have h3 : litFindByteNat x j % 128 < 128 := Nat.mod_lt _ (by decide)
    omega
  have h64 : (x &&& litFindSwarLo7).toNat + litFindSwarLo7.toNat < 2 ^ 64 := by
    have h := litFind_no_interbyte_carry (x &&& litFindSwarLo7).toNat litFindSwarLo7.toNat 8 hlane
    rw [Nat.mod_eq_of_lt (x &&& litFindSwarLo7).isLt, Nat.mod_eq_of_lt litFindSwarLo7.isLt] at h
    exact h
  refine ⟨h64, fun k hk => ?_⟩
  have hadd : ((x &&& litFindSwarLo7) + litFindSwarLo7).toNat =
      (x &&& litFindSwarLo7).toNat + litFindSwarLo7.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt h64]
  have hcarry := litFind_no_interbyte_carry (x &&& litFindSwarLo7).toNat litFindSwarLo7.toNat k
    (fun j hj => hlane j (by omega))
  unfold litFindByteNat
  rw [hadd, litFind_add_byte_no_carry _ _ k hcarry (hlane k hk)]
  have ha := litFind_and_lo7_byte x k hk
  have hb := litFind_lo7_byte k hk
  unfold litFindByteNat at ha hb
  rw [ha, hb]

/-- Exact MSB characterization of the 8-byte SWAR zero-byte mask:
bit `8 * k + 7` of `litFindSwarZeroMask x` is `true` iff byte lane `k` of `x` is `0`. -/
theorem litFindSwarZeroMask_msb (x : W) (k : Nat) (hk : k < 8) :
    (litFindSwarZeroMask x).getLsbD (8 * k + 7) = decide (litFindByteNat x k = 0) := by
  unfold litFindSwarZeroMask
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, litFind_lo7_bit_msb k hk, Bool.or_false]
  have hall : litFindSwarAll.getLsbD (8 * k + 7) = true := by
    unfold litFindSwarAll
    have : 8 * k + 7 < 64 := by omega
    rw [show (0xffffffffffffffff#64 : W) = BitVec.allOnes 64 from rfl,
      BitVec.getLsbD_allOnes, decide_eq_true this]
  rw [hall]
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, litFind_nat_testBit_msb7,
    litFind_nat_testBit_msb7]
  have hadd := (litFind_swar_add_no_carry x).2 k hk
  change ((decide (128 ≤ litFindByteNat ((x &&& litFindSwarLo7) + litFindSwarLo7) k) ||
    decide (128 ≤ litFindByteNat x k)) ^^ true) = decide (litFindByteNat x k = 0)
  rw [hadd]
  have hlt := litFindByteNat_lt x k
  by_cases hz : litFindByteNat x k = 0
  · simp [hz]
  · have hor : (decide (128 ≤ litFindByteNat x k % 128 + 127) ||
        decide (128 ≤ litFindByteNat x k)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [hor]
    simp [hz]

/-- Every non-MSB bit (`i % 8 ≠ 7`) of `litFindSwarZeroMask x` is `false`. -/
theorem litFindSwarZeroMask_non_msb (x : W) (i : Nat) (hi : i < 64) (hmod : i % 8 ≠ 7) :
    (litFindSwarZeroMask x).getLsbD i = false := by
  unfold litFindSwarZeroMask
  have hlo : litFindSwarLo7.getLsbD i = true := by
    have hk : i / 8 < 8 := by omega
    have hj : i % 8 < 7 := by omega
    have hsplit : 8 * (i / 8) + i % 8 = i := by omega
    rw [← hsplit]
    exact litFind_lo7_bit_low (i / 8) (i % 8) hk hj
  have hall : litFindSwarAll.getLsbD i = true := by
    unfold litFindSwarAll
    rw [show (0xffffffffffffffff#64 : W) = BitVec.allOnes 64 from rfl,
      BitVec.getLsbD_allOnes, decide_eq_true hi]
  simp [hlo, hall]

/-- Broadcast lane extraction: every byte lane `k < 8` of `litFindBroadcast b` equals `b.toNat`. -/
theorem litFindBroadcast_byte (b : UInt8) (k : Nat) (hk : k < 8) :
    litFindByteNat (litFindBroadcast b) k = b.toNat := by
  unfold litFindByteNat litFindBroadcast litFindSwarOnes
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have hmul : (BitVec.zeroExtend 64 b.toBitVec * 0x0101010101010101#64).toNat =
      b.toNat * 0x0101010101010101 := by
    rw [BitVec.toNat_mul]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change ((b.toNat % 2 ^ 64) * (0x0101010101010101 % 2 ^ 64)) % 2 ^ 64 =
      b.toNat * 0x0101010101010101
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 0x0101010101010101 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat * 0x0101010101010101 < 2 ^ 64)]
  rw [hmul]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.reduceMul, Nat.reducePow]; omega
  · simp only [Nat.reduceMul, Nat.reducePow]
    have hq : b.toNat * 0x0101010101010101 / 256 = b.toNat * 0x01010101010101 := by omega
    rw [hq]; omega
  · simp only [Nat.reduceMul, Nat.reducePow]
    have hq : b.toNat * 0x0101010101010101 / 65536 = b.toNat * 0x010101010101 := by omega
    rw [hq]; omega
  · simp only [Nat.reduceMul, Nat.reducePow]
    have hq : b.toNat * 0x0101010101010101 / 16777216 = b.toNat * 0x0101010101 := by omega
    rw [hq]; omega
  · simp only [Nat.reduceMul, Nat.reducePow]
    have hq : b.toNat * 0x0101010101010101 / 4294967296 = b.toNat * 0x01010101 := by omega
    rw [hq]; omega
  · simp only [Nat.reduceMul, Nat.reducePow]
    have hq : b.toNat * 0x0101010101010101 / 1099511627776 = b.toNat * 0x010101 := by omega
    rw [hq]; omega
  · simp only [Nat.reduceMul, Nat.reducePow]
    have hq : b.toNat * 0x0101010101010101 / 281474976710656 = b.toNat * 0x0101 := by omega
    rw [hq]; omega
  · simp only [Nat.reduceMul, Nat.reducePow]
    have hq : b.toNat * 0x0101010101010101 / 72057594037927936 = b.toNat := by omega
    rw [hq]; omega

private theorem litFind_zeroExtend64_u8_bit (b : UInt8) (i : Nat) :
    (BitVec.zeroExtend 64 b.toBitVec).getLsbD i = (decide (i < 8) && b.toBitVec.getLsbD i) := by
  by_cases hi : i < 8
  · rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega : i < 64), Bool.true_and,
      decide_eq_true hi, Bool.true_and]
  · rw [BitVec.getLsbD_setWidth, decide_eq_false hi, Bool.false_and]
    have hb0 : b.toBitVec.getLsbD i = false := by
      rw [← BitVec.testBit_toNat]
      have hlt : b.toBitVec.toNat < 2 ^ i := by
        have h1 : b.toBitVec.toNat < 256 := b.toBitVec.isLt
        have h2 : 256 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)
          simpa using this
        omega
      exact Nat.testBit_lt_two_pow hlt
    rw [hb0, Bool.and_false]

private theorem litFind_shifted_u8_bit (b : UInt8) (s i : Nat) (hi : i < 64) :
    ((BitVec.zeroExtend 64 b.toBitVec) <<< (8 * s)).getLsbD i =
      (decide (8 * s ≤ i ∧ i < 8 * s + 8) && b.toBitVec.getLsbD (i - 8 * s)) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and, litFind_zeroExtend64_u8_bit]
  by_cases h1 : i < 8 * s
  · have h2 : ¬ (8 * s ≤ i ∧ i < 8 * s + 8) := by omega
    simp [h1, h2]
  · by_cases h2 : i - 8 * s < 8
    · have h3 : 8 * s ≤ i ∧ i < 8 * s + 8 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (8 * s ≤ i ∧ i < 8 * s + 8) := by omega
      simp [h1, h2, h3]

private theorem litFind_readU64_bit (mem : NobleMemSem.Mem) (addr : W) (k j : Nat)
    (hk : k < 8) (hj : j < 8) :
    (readU64 mem addr).getLsbD (8 * k + j) = (mem (addr + w k)).toBitVec.getLsbD j := by
  have hi : 8 * k + j < 64 := by omega
  have hsh : ∀ s, s < 8 →
      ((BitVec.zeroExtend 64 (mem (addr + w s)).toBitVec) <<< BitVec.ofNat 64 (8 * s)).getLsbD
        (8 * k + j) =
      (decide (s = k) && (mem (addr + w s)).toBitVec.getLsbD j) := by
    intro s hs
    have hshift : (BitVec.zeroExtend 64 (mem (addr + w s)).toBitVec) <<< BitVec.ofNat 64 (8 * s) =
        (BitVec.zeroExtend 64 (mem (addr + w s)).toBitVec) <<< (8 * s) := by
      simp [BitVec.shiftLeft_eq', w_toNat (8 * s) (by omega)]
    rw [hshift, litFind_shifted_u8_bit _ s (8 * k + j) hi]
    by_cases hsk : s = k
    · subst hsk
      have hr : 8 * s ≤ 8 * s + j ∧ 8 * s + j < 8 * s + 8 := by omega
      simp [hr]
    · have hr : ¬ (8 * s ≤ 8 * k + j ∧ 8 * k + j < 8 * s + 8) := by omega
      simp [hsk, hr]
  unfold readU64
  simp only [BitVec.getLsbD_or]
  have h0 : (BitVec.zeroExtend 64 (mem addr).toBitVec).getLsbD (8 * k + j) =
      (decide (0 = k) && (mem (addr + w 0)).toBitVec.getLsbD j) := by
    rw [litFind_zeroExtend64_u8_bit]
    by_cases hk0 : k = 0
    · subst hk0; simp [hj, w]
    · have : ¬ (8 * k + j < 8) := by omega
      have hne : ¬ (0 = k) := by omega
      simp [this, hne]
  have h1 := hsh 1 (by decide)
  have h2 := hsh 2 (by decide)
  have h3 := hsh 3 (by decide)
  have h4 := hsh 4 (by decide)
  have h5 := hsh 5 (by decide)
  have h6 := hsh 6 (by decide)
  have h7 := hsh 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Lane extraction for little-endian `readU64`: byte lane `k < 8` equals `(mem (addr + w k)).toNat`. -/
theorem litFind_readU64_byte (mem : NobleMemSem.Mem) (addr : W) (k : Nat) (hk : k < 8) :
    litFindByteNat (readU64 mem addr) k = (mem (addr + w k)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · rw [litFindByteNat, ← litFind_nat_testBit_of_byte _ k j hj, BitVec.testBit_toNat,
      litFind_readU64_bit mem addr k j hk hj, ← BitVec.testBit_toNat, UInt8.toNat_toBitVec]
  · have h1 : litFindByteNat (readU64 mem addr) k < 2 ^ j := by
      have := litFindByteNat_lt (readU64 mem addr) k
      have : 256 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ j by omega)
        simpa using this
      omega
    have h2 : (mem (addr + w k)).toNat < 2 ^ j := by
      have := UInt8.toNat_lt (mem (addr + w k))
      have : 256 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ j by omega)
        simpa using this
      omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Byte lane `k < 8` of `x ^^^ y` is `0` iff lane `k` of `x` equals lane `k` of `y`. -/
theorem litFindByteNat_xor_eq_zero_iff (x y : W) (k : Nat) (hk : k < 8) :
    litFindByteNat (x ^^^ y) k = 0 ↔ litFindByteNat x k = litFindByteNat y k := by
  constructor
  · intro hz
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · have h0 : (litFindByteNat (x ^^^ y) k).testBit j = false := by rw [hz]; simp
      rw [litFindByteNat, ← litFind_nat_testBit_of_byte _ k j hj, BitVec.testBit_toNat,
        BitVec.getLsbD_xor, ← BitVec.testBit_toNat, ← BitVec.testBit_toNat,
        litFind_nat_testBit_of_byte _ k j hj, litFind_nat_testBit_of_byte _ k j hj] at h0
      cases h1 : (x.toNat / 2 ^ (8 * k) % 256).testBit j <;>
        cases h2 : (y.toNat / 2 ^ (8 * k) % 256).testBit j
      · simp [litFindByteNat, h1, h2]
      · simp [h1, h2] at h0
      · simp [h1, h2] at h0
      · simp [litFindByteNat, h1, h2]
    · have hpow : 256 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ j by omega)
        simpa using this
      rw [Nat.testBit_lt_two_pow (by have := litFindByteNat_lt x k; omega),
        Nat.testBit_lt_two_pow (by have := litFindByteNat_lt y k; omega)]
  · intro heq
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hj : j < 8
    · rw [litFindByteNat, ← litFind_nat_testBit_of_byte _ k j hj, BitVec.testBit_toNat,
        BitVec.getLsbD_xor, ← BitVec.testBit_toNat, ← BitVec.testBit_toNat,
        litFind_nat_testBit_of_byte _ k j hj, litFind_nat_testBit_of_byte _ k j hj]
      change ((litFindByteNat x k).testBit j ^^ (litFindByteNat y k).testBit j) = false
      rw [heq]
      simp
    · have hpow : 256 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ j by omega)
        simpa using this
      exact Nat.testBit_lt_two_pow (by have := litFindByteNat_lt (x ^^^ y) k; omega)

/-- Combined SWAR candidate-bit theorem: for `z = swarZero(w1 ^^^ bf) &&& swarZero(w2 ^^^ bl)` and
any lane `k < 8`, extracting bit `8 * k + 7` equals `1#64` iff BOTH `mem (addr1 + k) = b1` and
`mem (addr2 + k) = b2`. -/
theorem litFindSwar_cand_iff (mem : NobleMemSem.Mem) (addr1 addr2 : W) (b1 b2 : UInt8)
    (k : Nat) (hk : k < 8) :
    let z := litFindSwarZeroMask (readU64 mem addr1 ^^^ litFindBroadcast b1) &&&
             litFindSwarZeroMask (readU64 mem addr2 ^^^ litFindBroadcast b2)
    (((z >>> (8 * k + 7)) &&& 1#64) == 1#64) = true ↔
      (mem (addr1 + w k) = b1 ∧ mem (addr2 + w k) = b2) := by
  intro z
  have hbit : (((z >>> (8 * k + 7)) &&& 1#64) == 1#64) = true ↔ z.getLsbD (8 * k + 7) = true := by
    constructor
    · intro h
      have heq : (z >>> (8 * k + 7)) &&& 1#64 = 1#64 := beq_iff_eq.mp h
      have h0 := congrArg (fun v : W => v.getLsbD 0) heq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero] at h0
      simpa using h0
    · intro hb
      rw [beq_iff_eq]
      apply BitVec.eq_of_getLsbD_eq
      intro i
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
      cases i with
      | zero => simp [hb]
      | succ n => simp
  rw [hbit]
  simp only [z, BitVec.getLsbD_and, Bool.and_eq_true,
    litFindSwarZeroMask_msb _ k hk, decide_eq_true_eq,
    litFindByteNat_xor_eq_zero_iff _ _ k hk,
    litFind_readU64_byte mem _ k hk, litFindBroadcast_byte _ k hk]
  exact ⟨fun ⟨h1, h2⟩ => ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1),
      UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h2)⟩,
    fun ⟨h1, h2⟩ => ⟨by rw [h1], by rw [h2]⟩⟩

/-- When the combined SWAR mask `z = 0#64`, NO lane `k < 8` matches both first and last bytes. -/
theorem litFindSwar_zero_no_cand (mem : NobleMemSem.Mem) (addr1 addr2 : W) (b1 b2 : UInt8)
    (hz : (litFindSwarZeroMask (readU64 mem addr1 ^^^ litFindBroadcast b1) &&&
           litFindSwarZeroMask (readU64 mem addr2 ^^^ litFindBroadcast b2)) = 0#64)
    (k : Nat) (hk : k < 8) :
    ¬ (mem (addr1 + w k) = b1 ∧ mem (addr2 + w k) = b2) := by
  intro hboth
  have hcand := (litFindSwar_cand_iff mem addr1 addr2 b1 b2 k hk).mpr hboth
  rw [hz] at hcand
  simp at hcand

/-! ## 3. Region Memory Bridge for `call regs stk ctx hay` -/

private theorem fm_parts {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) :
    (regs .rdi).toNat + ctx.size ≤ 2^64 ∧ (regs .rsi).toNat + hay.size ≤ 2^64 ∧
    ((regs .rdi).toNat + ctx.size ≤ (regs .rsi).toNat ∨
      (regs .rsi).toNat + hay.size ≤ (regs .rdi).toNat) := by
  simp only [valid, call, total, disjoint, apart, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  omega

theorem locate_ctx {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) {k : Nat} (hk : k < ctx.size) :
    locate (call regs stk ctx hay).regions 0 (regs .rdi + w k).toNat 1 = some (k, false) := by
  obtain ⟨h1, -, -⟩ := fm_parts hv
  have hj : (regs .rdi + w k).toNat = (regs .rdi).toNat + k := toNat_add_w (by omega)
  have c1 : (decide ((regs .rdi).toNat ≤ (regs .rdi).toNat + k) &&
      decide ((regs .rdi).toNat + k + 1 ≤ (regs .rdi).toNat + ctx.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [call, locate, hj, c1, ↓reduceIte, Nat.zero_add, Nat.add_sub_cancel_left]

theorem locate_hay {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) {k : Nat} (hk : k < hay.size) :
    locate (call regs stk ctx hay).regions 0 (regs .rsi + w k).toNat 1 =
      some (ctx.size + k, false) := by
  obtain ⟨-, h2, h3⟩ := fm_parts hv
  have hj : (regs .rsi + w k).toNat = (regs .rsi).toNat + k := toNat_add_w (by omega)
  have c1 : (decide ((regs .rdi).toNat ≤ (regs .rsi).toNat + k) &&
      decide ((regs .rsi).toNat + k + 1 ≤ (regs .rdi).toNat + ctx.size)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (decide ((regs .rsi).toNat ≤ (regs .rsi).toNat + k) &&
      decide ((regs .rsi).toNat + k + 1 ≤ (regs .rsi).toNat + hay.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [call, locate, hj, c1, c2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
    Nat.add_sub_cancel_left]

theorem memOf_ctx {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) {k : Nat} (hk : k < ctx.size) :
    memOf (call regs stk ctx hay) (regs .rdi + w k) = ctx[k] := by
  unfold memOf
  rw [locate_ctx hv hk]
  simp only [call, Array.getElem?_append, show k < (ctx.map some).size by simp [hk], ↓reduceIte,
    Array.getElem?_map, Array.getElem?_eq_getElem hk, Option.map_some, Option.join_some,
    Option.getD_some]

theorem memOf_hay {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) {k : Nat} (hk : k < hay.size) :
    memOf (call regs stk ctx hay) (regs .rsi + w k) = hay[k] := by
  have hnot : ¬ (ctx.size + k < (ctx.map some).size) := by simp
  have hsub : ctx.size + k - (ctx.map some).size = k := by simp
  unfold memOf
  rw [locate_hay hv hk]
  simp only [call, Array.getElem?_append, hnot, ↓reduceIte, hsub, Array.getElem?_map,
    Array.getElem?_eq_getElem hk, Option.map_some, Option.join_some, Option.getD_some]

theorem callerVisibleMem_ctx0 {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) {k : Nat} (hk : k < ctx.size) :
    callerVisibleMem (call regs stk ctx hay) (call regs stk ctx hay).heap0 (regs .rdi + w k) =
      some ctx[k] := by
  unfold callerVisibleMem
  rw [locate_ctx hv hk]
  simp only [call, Array.getElem?_append, show k < (ctx.map some).size by simp [hk], ↓reduceIte,
    Array.getElem?_map, Array.getElem?_eq_getElem hk, Option.map_some, Option.join_some]

theorem callerVisibleMem_hay0 {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) {k : Nat} (hk : k < hay.size) :
    callerVisibleMem (call regs stk ctx hay) (call regs stk ctx hay).heap0 (regs .rsi + w k) =
      some hay[k] := by
  have hnot : ¬ (ctx.size + k < (ctx.map some).size) := by simp
  have hsub : ctx.size + k - (ctx.map some).size = k := by simp
  unfold callerVisibleMem
  rw [locate_hay hv hk]
  simp only [call, Array.getElem?_append, hnot, ↓reduceIte, hsub, Array.getElem?_map,
    Array.getElem?_eq_getElem hk, Option.map_some, Option.join_some]

theorem readU64_ctx_eq {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72) :
    readU64 (memOf (call regs stk ctx hay)) (regs .rdi + 0#64) = litFindReadU64Le ctx.toList := by
  have hb : ∀ i (hi : i < 8),
      memOf (call regs stk ctx hay) (regs .rdi + 0#64 + w i) = ctx.toList.getD i 0 := by
    intro i hi
    have hadd : regs .rdi + 0#64 + w i = regs .rdi + w i := by simp
    rw [hadd, memOf_ctx hv (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hctx]; omega : i < ctx.toList.length)]
  have h0 : memOf (call regs stk ctx hay) (regs .rdi + 0#64) = ctx.toList.getD 0 0 := by
    have := hb 0 (by decide)
    simpa [w] using this
  unfold readU64 litFindReadU64Le
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

/-! ## 4. Source-Level Functional Correctness of `NobleLitFindSource.source` -/

private theorem zeroExtend64_u8_beq (a b : UInt8) :
    (BitVec.zeroExtend 64 a.toBitVec == BitVec.zeroExtend 64 b.toBitVec) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    have ha : a.toBitVec.toNat < 2 ^ 64 := by have := a.toBitVec.isLt; omega
    have hb : b.toBitVec.toNat < 2 ^ 64 := by have := b.toBitVec.isLt; omega
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
  · intro h; rw [h]

private theorem sle_zero_neg2 : BitVec.sle 0#64 0xfffffffffffffffe#64 = false := rfl

private theorem sle_zero_w {n : Nat} (hn : n ≤ 65536) : BitVec.sle 0#64 (w n) = true := by
  simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond, show (0#64 : W).toNat = 0 from rfl,
    w_toNat n (by omega)]
  have h1 : 2 * 0 < 2 ^ 64 := by decide
  have h2 : 2 * n < 2 ^ 64 := by omega
  simp [h1, h2]

private theorem w_ne_neg2 {n : Nat} (hn : n ≤ 65536) : w n ≠ 0xfffffffffffffffe#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [w_toNat _ (by omega)] at this
  have h2 : (0xfffffffffffffffe#64 : W).toNat = 18446744073709551614 := rfl
  omega

/-- Read-only slots fixed across all five search loops inside `branch1`. -/
structure LitFindFirstMatchFix (regs : RegFile) (ctx : Array UInt8) (N : Nat) (env : SEnv) : Prop where
  s0  : env 0 = regs .rdi
  s1  : env 1 = regs .rsi
  s3  : env 3 = regs .rcx
  s4  : env 4 = 0#64
  s5  : env 5 = 1#64
  s6  : env 6 = 3#64
  s7  : env 7 = 7#64
  s8  : env 8 = 8#64
  s9  : env 9 = 64#64
  s12 : env 12 = litFindSwarLo7
  s13 : env 13 = litFindSwarAll
  s16 : env 16 = w N
  s25 : env 25 = litFindBroadcast (ctx.toList.getD 8 0)
  s26 : env 26 = litFindBroadcast (ctx.toList.getD (N + 7) 0)
  s27 : env 27 = w (N - 1)
  s31 : env 31 = w (N - 2)

private theorem LitFindFirstMatchFix.upd {regs : RegFile} {ctx : Array UInt8} {N : Nat} {env : SEnv}
    (h : LitFindFirstMatchFix regs ctx N env) {k : Nat}
    (hk : [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 25, 26, 27, 31].contains k = false) (v : W) :
    LitFindFirstMatchFix regs ctx N (X86_64CallLinkSem.updateSlot env k v) := by
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at hk
  obtain ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9, h12, h13, h16, h25, h26, h27, h31⟩ := hk
  obtain ⟨e0, e1, e3, e4, e5, e6, e7, e8, e9, e12, e13, e16, e25, e26, e27, e31⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [upd_apply, beq_iff_eq, Ne.symm h0, Ne.symm h1, Ne.symm h3, Ne.symm h4, Ne.symm h5,
      Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h12, Ne.symm h13, Ne.symm h16,
      Ne.symm h25, Ne.symm h26, Ne.symm h27, Ne.symm h31, ↓reduceIte] <;>
    assumption

local macro "fm_fix_upd" h:term : tactic =>
  `(tactic| (repeat (first | exact $h | refine LitFindFirstMatchFix.upd ?_ rfl _)))

/-- Search state invariant at scan boundary `pos`:
either no match exists before `pos` and `found = -2`, or `found = w idx` for the unique
smallest match `idx < pos`. -/
def LitFindState (needle haystack : List UInt8) (pos : Nat) (found : W) : Prop :=
  (found = 0xfffffffffffffffe#64 ∧ ∀ i < pos, ¬ litFindMatchAt needle haystack i) ∨
  (∃ idx, idx < pos ∧ found = w idx ∧ litFindMatchAt needle haystack idx ∧
    ∀ i < idx, ¬ litFindMatchAt needle haystack i)

/-- Final search outcome after all candidate positions have been checked. -/
def LitFindFinal (needle haystack : List UInt8) (found : W) : Prop :=
  (found = 0xfffffffffffffffe#64 ∧ ∀ i, ¬ litFindMatchAt needle haystack i) ∨
  (∃ idx, found = w idx ∧ litFindMatchAt needle haystack idx ∧
    ∀ i < idx, ¬ litFindMatchAt needle haystack i)

section SourceProof

variable {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}

private theorem fm_needle_len (hctx : ctx.size = 72)
    (hN : (litFindReadU64Le ctx.toList).toNat ≤ 64) :
    (litFindNeedle ctx.toList).length = (litFindReadU64Le ctx.toList).toNat :=
  litFindNeedle_length (by simp [hctx]) hN

private theorem fm_needle_byte (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72) (hN : (litFindReadU64Le ctx.toList).toNat ≤ 64)
    {j : Nat} (hj : j < (litFindReadU64Le ctx.toList).toNat) :
    memOf (call regs stk ctx hay) (regs .rdi + w (j + 8)) =
      (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx hN]; exact hj) := by
  rw [show j + 8 = 8 + j by omega, memOf_ctx hv (by omega)]
  have h1 := litFindNeedle_getElem (ctx := ctx.toList) (by simp [hctx]) hN
    (by rw [fm_needle_len hctx hN]; exact hj)
  simpa using h1.symm

private theorem fm_hay_byte (hv : valid layout (call regs stk ctx hay) = true)
    {k : Nat} (hk : k < hay.size) :
    memOf (call regs stk ctx hay) (regs .rsi + w k) = hay.toList[k]'(by simpa using hk) := by
  rw [memOf_hay hv hk]
  rfl

/-! ### Loop 4: full byte-by-byte compare in the scalar tail -/

private theorem fm_loop4_step (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72)
    {N P k : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN : N ≤ 64) (hk : k < N) (hP : P + N ≤ hay.size)
    {env : SEnv} {mw : World} {g : Gh} {foundVal : W}
    (hmw : mw = ⟨memOf (call regs stk ctx hay)⟩)
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h82 : env 82 = w k) (h34 : env 34 = w P) (h33 : env 33 = foundVal)
    (hsame :
      (env 81 = 1#64 ∧ ∀ j (hj : j < k),
        hay.toList[P + j]'(by simp; omega) =
          (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx (by omega)]; omega)) ∨
      (env 81 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P)) :
    let r := stepG (evalG (call regs stk ctx hay) loop4) 82 (w k) env mw g
    (r.2.2.1 = .cont ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 82 = w (k + 1) ∧ r.1 34 = w P ∧
      r.1 33 = foundVal ∧
      ((r.1 81 = 1#64 ∧ ∀ j (hj : j < k + 1),
          hay.toList[P + j]'(by simp; omega) =
            (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx (by omega)]; omega)) ∨
        (r.1 81 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P))) ∨
    (r.2.2.1 = .brk ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 34 = w P ∧ r.1 33 = foundVal ∧
      r.1 81 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P) := by
  subst hmw
  intro r
  have hr : r = stepG (fun e m g0 => evalListG (call regs stk ctx hay) [loop4] e m g0) 82
      (w k) env ⟨memOf (call regs stk ctx hay)⟩ g := by
    simp only [r, evalListG_single]
  rw [hr]
  unfold loop4
  run_src
  rcases hsame with ⟨h81, hall⟩ | ⟨h81, hno⟩
  · left
    have hne : ((1#64 : W) == 0#64) = false := rfl
    simp only [stepG, evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, hf.s0, hf.s1, hf.s8, h34, h33, h82, h81, hne, zero_ne]
    refine ⟨trivial, trivial, by fm_fix_upd hf, ?_, trivial, trivial, ?_⟩
    · simp only [w, BitVec.ofNat_add]
    · have haddH : w P + w k = w (P + k) := by simp [w, BitVec.ofNat_add]
      have haddN : w k + 8#64 = w (k + 8) := by simp [w, BitVec.ofNat_add]
      simp only [readLoadWidth, readU8Bv, haddH, haddN,
        fm_hay_byte hv (by omega : P + k < hay.size),
        fm_needle_byte hv hctx (by omega) (by omega : k < (litFindReadU64Le ctx.toList).toNat),
        zeroExtend64_u8_beq]
      by_cases heq : hay.toList[P + k]'(by simp; omega) =
          (litFindNeedle ctx.toList)[k]'(by rw [fm_needle_len hctx (by omega)]; omega)
      · left
        simp only [heq, beq_self_eq_true, ↓reduceIte, true_and]
        intro j hj
        by_cases hjk : j < k
        · exact hall j hjk
        · have hj_eq : j = k := by omega
          subst hj_eq
          exact heq
      · right
        have hbf : (hay.toList[P + k]'(by simp; omega) ==
            (litFindNeedle ctx.toList)[k]'(by rw [fm_needle_len hctx (by omega)]; omega)) = false :=
          beq_eq_false_iff_ne.mpr heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, true_and]
        intro hmatch
        exact heq (hmatch.2 k (by rw [fm_needle_len hctx (by omega)]; omega))
  · right
    simp only [stepG, evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, h81, one_ne, h34, h33]
    exact ⟨trivial, trivial, by fm_fix_upd hf, trivial, trivial, trivial, hno⟩

private theorem fm_loop4_run (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72)
    {N P : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN : N ≤ 64) (hP : P + N ≤ hay.size)
    {env : SEnv} {g : Gh} {foundVal : W}
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h34 : env 34 = w P) (h33 : env 33 = foundVal) (h81 : env 81 = 1#64) :
    let res := loopRes (call regs stk ctx hay) 16 82 loop4 env ⟨memOf (call regs stk ctx hay)⟩ g
    res.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
    LitFindFirstMatchFix regs ctx N res.1 ∧
    res.1 34 = w P ∧
    res.1 33 = foundVal ∧
    ((res.1 81 = 1#64 ∧ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P) ∨
      (res.1 81 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P)) := by
  refine loop_brk
    (fun k e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
      e 82 = w k ∧ e 34 = w P ∧ e 33 = foundVal ∧
      ((e 81 = 1#64 ∧ ∀ j (_hj : j < k) (hjN : j < N),
          hay.toList[P + j]'(by simp; omega) =
            (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx (by omega)]; omega)) ∨
        (e 81 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P)))
    (fun e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
      e 34 = w P ∧ e 33 = foundVal ∧
      ((e 81 = 1#64 ∧ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P) ∨
        (e 81 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P)))
    (N := N) (by rw [hf.s16]; exact w_toNat _ (by omega))
    (fun k e m g0 hk ⟨hm, f, h82, h34', h33', hs⟩ => by
      have hs' :
          (e 81 = 1#64 ∧ ∀ j (hj : j < k),
            hay.toList[P + j]'(by simp; omega) =
              (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx (by omega)]; omega)) ∨
          (e 81 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList P) := by
        rcases hs with ⟨h1, hall⟩ | h0
        · exact Or.inl ⟨h1, fun j hj => hall j hj (by omega)⟩
        · exact Or.inr h0
      rcases fm_loop4_step hv hctx hNeq hN hk hP hm f h82 h34' h33' hs' with
        ⟨hc, hm', f', h82', h34'', h33'', hs''⟩ | ⟨hb, hm', f', h34'', h33'', h81', hno⟩
      · refine Or.inl ⟨hc, hm', f', h82', h34'', h33'', ?_⟩
        rcases hs'' with ⟨h1, hall⟩ | h0
        · exact Or.inl ⟨h1, fun j hj _ => hall j hj⟩
        · exact Or.inr h0
      · exact Or.inr ⟨hb, hm', f', h34'', h33'', Or.inr ⟨h81', hno⟩⟩)
    (fun e m _ ⟨hm, f, _, h34', h33', hs⟩ => by
      refine ⟨hm, f, h34', h33', ?_⟩
      rcases hs with ⟨h81', hall⟩ | ⟨h81', hno⟩
      · left
        refine ⟨h81', ?_, fun j hj => ?_⟩
        · rw [fm_needle_len hctx (by omega)]; simp; omega
        · have hjN : j < N := by rw [fm_needle_len hctx (by omega)] at hj; omega
          exact hall j hjN hjN
      · exact Or.inr ⟨h81', hno⟩)
    ⟨rfl, by fm_fix_upd hf, by simp [upd_apply, w],
      by simp [upd_apply, h34], by simp [upd_apply, h33],
      Or.inl ⟨by simp [upd_apply, h81], fun j hj _ => by omega⟩⟩

/-! ### Loop 2: middle-byte compare for a SWAR candidate at `Q` -/

private theorem fm_loop2_step (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72)
    {N P Q j0 k : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN : N ≤ 64) (hj0 : j0 < N - 2) (hQ : Q + N ≤ hay.size)
    {env : SEnv} {mw : World} {g : Gh} {zVal foundVal : W}
    (hmw : mw = ⟨memOf (call regs stk ctx hay)⟩)
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h67 : env 67 = w j0) (h65 : env 65 = w Q) (h34 : env 34 = w P)
    (h56 : env 56 = zVal) (h58 : env 58 = w k) (h33 : env 33 = foundVal)
    (hsame :
      (env 66 = 1#64 ∧ ∀ j (hj1 : 1 ≤ j) (hj2 : j < j0 + 1),
        hay.toList[Q + j]'(by simp; omega) =
          (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx (by omega)]; omega)) ∨
      (env 66 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q)) :
    let r := stepG (evalG (call regs stk ctx hay) loop2) 67 (w j0) env mw g
    (r.2.2.1 = .cont ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 67 = w (j0 + 1) ∧ r.1 65 = w Q ∧
      r.1 34 = w P ∧ r.1 56 = zVal ∧ r.1 58 = w k ∧ r.1 33 = foundVal ∧
      ((r.1 66 = 1#64 ∧ ∀ j (hj1 : 1 ≤ j) (hj2 : j < j0 + 2),
          hay.toList[Q + j]'(by simp; omega) =
            (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx (by omega)]; omega)) ∨
        (r.1 66 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q))) ∨
    (r.2.2.1 = .brk ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 65 = w Q ∧ r.1 34 = w P ∧
      r.1 56 = zVal ∧ r.1 58 = w k ∧ r.1 33 = foundVal ∧
      r.1 66 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q) := by
  subst hmw
  intro r
  have hr : r = stepG (fun e m g0 => evalListG (call regs stk ctx hay) [loop2] e m g0) 67
      (w j0) env ⟨memOf (call regs stk ctx hay)⟩ g := by
    simp only [r, evalListG_single]
  rw [hr]
  unfold loop2
  run_src
  rcases hsame with ⟨h66, hall⟩ | ⟨h66, hno⟩
  · left
    have hne : ((1#64 : W) == 0#64) = false := rfl
    simp only [stepG, evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, hf.s5, hf.s0, hf.s1, hf.s8, h65, h34, h56, h58, h33, h67, h66,
      hne, zero_ne]
    refine ⟨trivial, trivial, by fm_fix_upd hf, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · simp only [w, BitVec.ofNat_add]
    · have haddH : w Q + (w j0 + 1#64) = w (Q + (j0 + 1)) := by simp [w, BitVec.ofNat_add]
      have haddN : w j0 + 1#64 + 8#64 = w ((j0 + 1) + 8) := by simp [w, BitVec.ofNat_add]
      simp only [readLoadWidth, readU8Bv, haddH, haddN,
        fm_hay_byte hv (by omega : Q + (j0 + 1) < hay.size),
        fm_needle_byte hv hctx (by omega) (by omega : j0 + 1 < (litFindReadU64Le ctx.toList).toNat),
        zeroExtend64_u8_beq]
      by_cases heq : hay.toList[Q + (j0 + 1)]'(by simp; omega) =
          (litFindNeedle ctx.toList)[j0 + 1]'(by rw [fm_needle_len hctx (by omega)]; omega)
      · left
        simp only [heq, beq_self_eq_true, ↓reduceIte, true_and]
        intro j hj1 hj2
        by_cases hlt : j < j0 + 1
        · exact hall j hj1 hlt
        · have hj_eq : j = j0 + 1 := by omega
          subst hj_eq
          exact heq
      · right
        have hbf : (hay.toList[Q + (j0 + 1)]'(by simp; omega) ==
            (litFindNeedle ctx.toList)[j0 + 1]'(by rw [fm_needle_len hctx (by omega)]; omega)) = false :=
          beq_eq_false_iff_ne.mpr heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, true_and]
        intro hmatch
        exact heq (hmatch.2 (j0 + 1) (by rw [fm_needle_len hctx (by omega)]; omega))
  · right
    simp only [stepG, evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, h66, one_ne, h65, h34, h56, h58, h33]
    exact ⟨trivial, trivial, by fm_fix_upd hf, trivial, trivial, trivial, trivial, trivial, trivial, hno⟩

private theorem fm_loop2_run (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72)
    {N P Q k : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN1 : 1 ≤ N) (hN : N ≤ 64) (hQ : Q + N ≤ hay.size)
    (hfirst : hay.toList[Q + 0]'(by simp; omega) =
      (litFindNeedle ctx.toList)[0]'(by rw [fm_needle_len hctx (by omega)]; omega))
    (hlast : hay.toList[Q + (N - 1)]'(by simp; omega) =
      (litFindNeedle ctx.toList)[N - 1]'(by rw [fm_needle_len hctx (by omega)]; omega))
    {env : SEnv} {g : Gh} {zVal foundVal : W}
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h65 : env 65 = w Q) (h34 : env 34 = w P) (h56 : env 56 = zVal)
    (h58 : env 58 = w k) (h33 : env 33 = foundVal) (h66 : env 66 = 1#64) :
    let res := loopRes (call regs stk ctx hay) 31 67 loop2 env ⟨memOf (call regs stk ctx hay)⟩ g
    res.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
    LitFindFirstMatchFix regs ctx N res.1 ∧
    res.1 65 = w Q ∧ res.1 34 = w P ∧ res.1 56 = zVal ∧ res.1 58 = w k ∧
    res.1 33 = foundVal ∧
    ((res.1 66 = 1#64 ∧ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q) ∨
      (res.1 66 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q)) := by
  refine loop_brk
    (fun j0 e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
      e 67 = w j0 ∧ e 65 = w Q ∧ e 34 = w P ∧ e 56 = zVal ∧ e 58 = w k ∧ e 33 = foundVal ∧
      ((e 66 = 1#64 ∧ ∀ j (_hj1 : 1 ≤ j) (_hj2 : j < j0 + 1) (hjN : j < N),
          hay.toList[Q + j]'(by simp; omega) =
            (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx (by omega)]; omega)) ∨
        (e 66 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q)))
    (fun e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
      e 65 = w Q ∧ e 34 = w P ∧ e 56 = zVal ∧ e 58 = w k ∧ e 33 = foundVal ∧
      ((e 66 = 1#64 ∧ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q) ∨
        (e 66 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q)))
    (N := N - 2) (by rw [hf.s31]; exact w_toNat _ (by omega))
    (fun j0 e m g0 hj0 ⟨hm, f, h67, h65', h34', h56', h58', h33', hs⟩ => by
      have hs' :
          (e 66 = 1#64 ∧ ∀ j (hj1 : 1 ≤ j) (hj2 : j < j0 + 1),
            hay.toList[Q + j]'(by simp; omega) =
              (litFindNeedle ctx.toList)[j]'(by rw [fm_needle_len hctx (by omega)]; omega)) ∨
          (e 66 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList Q) := by
        rcases hs with ⟨h1, hall⟩ | h0
        · exact Or.inl ⟨h1, fun j hj1 hj2 => hall j hj1 hj2 (by omega)⟩
        · exact Or.inr h0
      rcases fm_loop2_step hv hctx hNeq hN hj0 hQ hm f h67 h65' h34' h56' h58' h33' hs' with
        ⟨hc, hm', f', h67', h65'', h34'', h56'', h58'', h33'', hs''⟩ |
        ⟨hb, hm', f', h65'', h34'', h56'', h58'', h33'', h66', hno⟩
      · refine Or.inl ⟨hc, hm', f', h67', h65'', h34'', h56'', h58'', h33'', ?_⟩
        rcases hs'' with ⟨h1, hall⟩ | h0
        · exact Or.inl ⟨h1, fun j hj1 hj2 _ => hall j hj1 hj2⟩
        · exact Or.inr h0
      · exact Or.inr ⟨hb, hm', f', h65'', h34'', h56'', h58'', h33'', Or.inr ⟨h66', hno⟩⟩)
    (fun e m _ ⟨hm, f, _, h65', h34', h56', h58', h33', hs⟩ => by
      refine ⟨hm, f, h65', h34', h56', h58', h33', ?_⟩
      rcases hs with ⟨h66', hall⟩ | ⟨h66', hno⟩
      · left
        refine ⟨h66', ?_, fun j hj => ?_⟩
        · rw [fm_needle_len hctx (by omega)]; simp; omega
        · have hjN : j < N := by rw [fm_needle_len hctx (by omega)] at hj; omega
          by_cases hj0 : j = 0
          · subst hj0; exact hfirst
          · by_cases hjl : j = N - 1
            · subst hjl; exact hlast
            · exact hall j (by omega) (by omega) hjN
      · exact Or.inr ⟨h66', hno⟩)
    ⟨rfl, by fm_fix_upd hf, by simp [upd_apply, w],
      by simp [upd_apply, h65], by simp [upd_apply, h34], by simp [upd_apply, h56],
      by simp [upd_apply, h58], by simp [upd_apply, h33],
      Or.inl ⟨by simp [upd_apply, h66], fun j hj1 hj2 _ => by omega⟩⟩

/-! ### Loop 1: the 8 SWAR candidate lanes at block `P` -/

private theorem fm_loop1_body (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72) (hL : hay.size ≤ 65536)
    {N P k : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN1 : 1 ≤ N) (hN : N ≤ 64) (hk : k < 8) (hP : P + N + 7 ≤ hay.size)
    {env : SEnv} {g : Gh} {zVal : W}
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h58 : env 58 = w k) (h34 : env 34 = w P) (h56 : env 56 = zVal)
    (hz : ∀ j (hj : j < 8),
      (((zVal >>> (8 * j + 7)) &&& 1#64) == 1#64) = true ↔
        (hay.toList[P + j]'(by simp; omega) =
            (litFindNeedle ctx.toList)[0]'(by rw [fm_needle_len hctx (by omega)]; omega) ∧
         hay.toList[P + j + (N - 1)]'(by simp; omega) =
            (litFindNeedle ctx.toList)[N - 1]'(by rw [fm_needle_len hctx (by omega)]; omega)))
    (hst : LitFindState (litFindNeedle ctx.toList) hay.toList (P + k) (env 33)) :
    let r := evalG (call regs stk ctx hay) loop1 env ⟨memOf (call regs stk ctx hay)⟩ g
    (r.2.2.1 = .cont ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 34 = w P ∧ r.1 56 = zVal ∧
      LitFindState (litFindNeedle ctx.toList) hay.toList (P + (k + 1)) (r.1 33)) ∨
    (r.2.2.1 = .brk ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 34 = w P ∧
      LitFindState (litFindNeedle ctx.toList) hay.toList (P + 8) (r.1 33)) := by
  dsimp only
  rw [← evalListG_single]
  unfold loop1 branch3
  run_src
  rcases hst with ⟨h33, hnone⟩ | ⟨idx, hidx, h33, hmatch, hmin⟩
  · have hsle : BitVec.sle 0#64 (env 33) = false := by rw [h33]; exact sle_zero_neg2
    have hshl : (w k <<< ((3#64 : W).toNat % 64)) + 7#64 = w (8 * k + 7) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, w_toNat _ (by omega : k < 2^64),
        w_toNat _ (by omega : 8 * k + 7 < 2^64), show (3#64 : W).toNat = 3 from rfl,
        show (7#64 : W).toNat = 7 from rfl, show 3 % 64 = 3 from rfl, show 2 ^ 3 = 8 from rfl]
      omega
    have hmod : (w (8 * k + 7)).toNat % 64 = 8 * k + 7 := by
      rw [w_toNat _ (by omega)]; omega
    simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, hf.s5, hf.s6, hf.s7, h58, h56, hsle, zero_ne, hshl, hmod, flag_ne]
    by_cases hcand : (((zVal >>> (8 * k + 7)) &&& 1#64) == 1#64) = true
    · obtain ⟨hfirst, hlast⟩ := (hz k hk).mp hcand
      have hfirst' : hay.toList[(P + k) + 0]'(by simp; omega) =
          (litFindNeedle ctx.toList)[0]'(by rw [fm_needle_len hctx (by omega)]; omega) := by
        simpa using hfirst
      simp only [hcand, ↓reduceIte]
      have hQeq : w P + w k = w (P + k) := by simp [w, BitVec.ofNat_add]
      refine el_loop_out
        (fun e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
          e 65 = w (P + k) ∧ e 34 = w P ∧ e 56 = zVal ∧ e 58 = w k ∧
          e 33 = 0xfffffffffffffffe#64 ∧
          ((e 66 = 1#64 ∧ litFindMatchAt (litFindNeedle ctx.toList) hay.toList (P + k)) ∨
            (e 66 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList (P + k))))
        ?_
        (fun r =>
          (r.2.2.1 = .cont ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
            LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 34 = w P ∧ r.1 56 = zVal ∧
            LitFindState (litFindNeedle ctx.toList) hay.toList (P + (k + 1)) (r.1 33)) ∨
          (r.2.2.1 = .brk ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
            LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 34 = w P ∧
            LitFindState (litFindNeedle ctx.toList) hay.toList (P + 8) (r.1 33)))
        ?_
      · exact fm_loop2_run hv hctx hNeq hN1 hN (P := P) (Q := P + k) (k := k) (by omega)
          hfirst' hlast (zVal := zVal) (foundVal := 0xfffffffffffffffe#64)
          (by fm_fix_upd hf)
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                evalScalarBinOp, h34, h58, hQeq])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h34])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h56])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h58])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h33])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true])
      · intro e2 m2 g2 ⟨hm2, hf2, h65_2, h34_2, h56_2, _, h33_2, h66_2⟩
        subst hm2
        run_src
        left
        rcases h66_2 with ⟨h66_1, hmatchQ⟩ | ⟨h66_0, hnoQ⟩
        · simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
            Bool.false_eq_true, hf2.s5, h66_1, one_ne, h65_2, h34_2, h56_2]
          exact ⟨trivial, trivial, by fm_fix_upd hf2, trivial, trivial,
            Or.inr ⟨P + k, by omega, rfl, hmatchQ, hnone⟩⟩
        · have hne01 : ((0#64 : W) == 1#64) = false := rfl
          simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
            Bool.false_eq_true, hf2.s5, h66_0, hne01, zero_ne, h34_2, h56_2, h33_2]
          refine ⟨trivial, trivial, by fm_fix_upd hf2, trivial, trivial, Or.inl ⟨rfl, fun i hi => ?_⟩⟩
          by_cases hil : i < P + k
          · exact hnone i hil
          · have hi_eq : i = P + k := by omega
            subst hi_eq
            exact hnoQ
    · have hcandF : (((zVal >>> (8 * k + 7)) &&& 1#64) == 1#64) = false := by
        cases h : (((zVal >>> (8 * k + 7)) &&& 1#64) == 1#64)
        · rfl
        · exact False.elim (hcand h)
      have hnoQ : ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList (P + k) := by
        intro hmatch
        have hf0 := hmatch.2 0 (by rw [fm_needle_len hctx (by omega)]; omega)
        have hl0 := hmatch.2 (N - 1) (by rw [fm_needle_len hctx (by omega)]; omega)
        have hf0' : hay.toList[P + k]'(by simp; omega) =
            (litFindNeedle ctx.toList)[0]'(by rw [fm_needle_len hctx (by omega)]; omega) := by
          simpa using hf0
        exact hcand ((hz k hk).mpr ⟨hf0', hl0⟩)
      simp only [hcandF, Bool.false_eq_true, ↓reduceIte, el_nil]
      left
      refine ⟨trivial, trivial, by fm_fix_upd hf,
        by simp [upd_apply, h34], by simp [upd_apply, h56], ?_⟩
      simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h33]
      refine Or.inl ⟨rfl, fun i hi => ?_⟩
      by_cases hil : i < P + k
      · exact hnone i hil
      · have hi_eq : i = P + k := by omega
        subst hi_eq
        exact hnoQ
  · have hsle : BitVec.sle 0#64 (w idx) = true := sle_zero_w (by omega)
    right
    simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, hf.s4, h33, hsle, one_ne, h34]
    exact ⟨trivial, trivial, by fm_fix_upd hf, trivial, Or.inr ⟨idx, by omega, rfl, hmatch, hmin⟩⟩

private theorem fm_loop1_run (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72) (hL : hay.size ≤ 65536)
    {N P : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN1 : 1 ≤ N) (hN : N ≤ 64) (hP : P + N + 7 ≤ hay.size)
    {env : SEnv} {g : Gh} {zVal : W}
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h34 : env 34 = w P) (h56 : env 56 = zVal)
    (hz : ∀ j (hj : j < 8),
      (((zVal >>> (8 * j + 7)) &&& 1#64) == 1#64) = true ↔
        (hay.toList[P + j]'(by simp; omega) =
            (litFindNeedle ctx.toList)[0]'(by rw [fm_needle_len hctx (by omega)]; omega) ∧
         hay.toList[P + j + (N - 1)]'(by simp; omega) =
            (litFindNeedle ctx.toList)[N - 1]'(by rw [fm_needle_len hctx (by omega)]; omega)))
    (hst : LitFindState (litFindNeedle ctx.toList) hay.toList P (env 33)) :
    let res := loopRes (call regs stk ctx hay) 8 58 loop1 env ⟨memOf (call regs stk ctx hay)⟩ g
    res.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
    LitFindFirstMatchFix regs ctx N res.1 ∧
    res.1 34 = w P ∧
    LitFindState (litFindNeedle ctx.toList) hay.toList (P + 8) (res.1 33) := by
  refine loop_brk
    (fun k e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
      e 58 = w k ∧ e 34 = w P ∧ e 56 = zVal ∧
      LitFindState (litFindNeedle ctx.toList) hay.toList (P + k) (e 33))
    (fun e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
      e 34 = w P ∧ LitFindState (litFindNeedle ctx.toList) hay.toList (P + 8) (e 33))
    (N := 8) (by rw [hf.s8]; rfl)
    (fun k e m g0 hk ⟨hm, f, h58, h34', h56', hst'⟩ => by
      subst hm
      have hb := fm_loop1_body hv hctx hL hNeq hN1 hN hk hP (g := g0) f h58 h34' h56' hz hst'
      rcases hev : evalG (call regs stk ctx hay) loop1 e ⟨memOf (call regs stk ctx hay)⟩ g0 with
        ⟨e1, m1, c1, g1⟩
      rw [hev] at hb
      dsimp only at hb
      rcases hb with ⟨hc, hm1, f1, h34_1, h56_1, hst1⟩ | ⟨hb1, hm1, f1, h34_1, hst1⟩
      · subst hc
        simp only [stepG, hev]
        refine Or.inl ⟨trivial, hm1, by fm_fix_upd f1, ?_, ?_, ?_, ?_⟩
        · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w, BitVec.ofNat_add]
        · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34_1]
        · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h56_1]
        · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hst1
      · subst hb1
        simp only [stepG, hev]
        exact Or.inr ⟨trivial, hm1, f1, h34_1, hst1⟩)
    (fun e m _ ⟨hm, f, _, h34', _, hst'⟩ => ⟨hm, f, h34', hst'⟩)
    ⟨rfl, by fm_fix_upd hf, by simp [upd_apply, w],
      by simp [upd_apply, h34], by simp [upd_apply, h56],
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hst⟩

/-! ### Loop 0: 8-wide SWAR main loop -/

private theorem fm_loop0_body (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72) (hrcx : regs .rcx = w hay.size) (hL : hay.size ≤ 65536)
    {N it : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN1 : 1 ≤ N) (hN : N ≤ 64) (hit : it < hay.size / 8)
    {env : SEnv} {g : Gh}
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h34 : env 34 = w (8 * it))
    (hst : LitFindState (litFindNeedle ctx.toList) hay.toList (8 * it) (env 33)) :
    let r := evalG (call regs stk ctx hay) loop0 env ⟨memOf (call regs stk ctx hay)⟩ g
    (r.2.2.1 = .cont ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 34 = w (8 * (it + 1)) ∧
      LitFindState (litFindNeedle ctx.toList) hay.toList (8 * (it + 1)) (r.1 33)) ∨
    (r.2.2.1 = .brk ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧
      ∃ P, r.1 34 = w P ∧ P ≤ hay.size ∧
        LitFindState (litFindNeedle ctx.toList) hay.toList P (r.1 33) ∧
        (r.1 33 = 0xfffffffffffffffe#64 → hay.size < P + N + 7)) := by
  dsimp only
  rw [← evalListG_single]
  unfold loop0 branch2
  run_src
  let P := 8 * it
  have hPle : P ≤ hay.size := by omega
  have haddPN7 : w (8 * it) + w N + 7#64 = w (8 * it + N + 7) := by simp [w, BitVec.ofNat_add]
  have hult : BitVec.ult (w hay.size) (w (8 * it) + w N + 7#64) = decide (hay.size < 8 * it + N + 7) := by
    rw [haddPN7, ult_w (by omega) (by omega)]
  simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
    Bool.false_eq_true, hf.s1, hf.s3, hf.s4, hf.s7, hf.s8, hf.s12, hf.s13, hf.s16, hf.s25, hf.s26,
    hf.s27, h34, hrcx, flag_or, flag_ne, hult]
  rcases hst with ⟨h33, hnone⟩ | ⟨idx, hidx, h33, hmatch, hmin⟩
  · have hsle : BitVec.sle 0#64 (env 33) = false := by rw [h33]; exact sle_zero_neg2
    simp only [hsle, Bool.or_false]
    by_cases hpast : hay.size < 8 * it + N + 7
    · right
      simp only [hpast, decide_true, ↓reduceIte]
      exact ⟨trivial, trivial, by fm_fix_upd hf, P, by simp [h34, P], hPle,
        Or.inl ⟨by simp [h33], hnone⟩, fun _ => hpast⟩
    · have hfit : P + N + 7 ≤ hay.size := by omega
      have hbf : ctx.toList.getD 8 0 =
          (litFindNeedle ctx.toList)[0]'(by rw [fm_needle_len hctx (by omega)]; omega) := by
        have h1 := litFindNeedle_getElem (ctx := ctx.toList) (by simp [hctx]) (by omega)
          (by rw [fm_needle_len hctx (by omega)]; omega : 0 < (litFindNeedle ctx.toList).length)
        rw [h1]
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hctx] : 8 < ctx.toList.length)]
      have hbl : ctx.toList.getD (N + 7) 0 =
          (litFindNeedle ctx.toList)[N - 1]'(by rw [fm_needle_len hctx (by omega)]; omega) := by
        have h1 := litFindNeedle_getElem (ctx := ctx.toList) (by simp [hctx]) (by omega)
          (by rw [fm_needle_len hctx (by omega)]; omega : N - 1 < (litFindNeedle ctx.toList).length)
        rw [h1]
        have heqIdx : 8 + (N - 1) = N + 7 := by omega
        simp [heqIdx, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hctx]; omega : N + 7 < ctx.toList.length)]
      let b1 := (litFindNeedle ctx.toList)[0]'(by rw [fm_needle_len hctx (by omega)]; omega)
      let b2 := (litFindNeedle ctx.toList)[N - 1]'(by rw [fm_needle_len hctx (by omega)]; omega)
      let addr1 := regs .rsi + w P
      let addr2 := regs .rsi + (w P + w (N - 1))
      let zVal :=
        litFindSwarZeroMask (readU64 (memOf (call regs stk ctx hay)) addr1 ^^^ litFindBroadcast b1) &&&
        litFindSwarZeroMask (readU64 (memOf (call regs stk ctx hay)) addr2 ^^^ litFindBroadcast b2)
      have hz_iff : ∀ j (hj : j < 8),
          (((zVal >>> (8 * j + 7)) &&& 1#64) == 1#64) = true ↔
            (hay.toList[P + j]'(by simp; omega) = b1 ∧
             hay.toList[P + j + (N - 1)]'(by simp; omega) = b2) := by
        intro j hj
        have hc := litFindSwar_cand_iff (memOf (call regs stk ctx hay)) addr1 addr2 b1 b2 j hj
        have ha1 : addr1 + w j = regs .rsi + w (P + j) := by
          simp [addr1, BitVec.add_assoc, w, BitVec.ofNat_add]
        have ha2 : addr2 + w j = regs .rsi + w (P + j + (N - 1)) := by
          have hidx_eq : P + (N - 1) + j = P + j + (N - 1) := by omega
          have hsum : w P + w (N - 1) + w j = w (P + j + (N - 1)) := by
            simp only [w, ← BitVec.ofNat_add, hidx_eq]
          show regs .rsi + (w P + w (N - 1)) + w j = regs .rsi + w (P + j + (N - 1))
          rw [BitVec.add_assoc, hsum]
        rw [ha1, ha2, fm_hay_byte hv (by omega), fm_hay_byte hv (by omega)] at hc
        exact hc
      simp only [hpast, decide_false, Bool.false_eq_true, ↓reduceIte, readLoadWidth, hbf, hbl]
      split
      · rename_i hznz
        refine el_loop_out
          (fun e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
            e 34 = w P ∧ LitFindState (litFindNeedle ctx.toList) hay.toList (P + 8) (e 33))
          ?_
          (fun r =>
            (r.2.2.1 = .cont ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
              LitFindFirstMatchFix regs ctx N r.1 ∧ r.1 34 = w (8 * (it + 1)) ∧
              LitFindState (litFindNeedle ctx.toList) hay.toList (8 * (it + 1)) (r.1 33)) ∨
            (r.2.2.1 = .brk ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
              LitFindFirstMatchFix regs ctx N r.1 ∧
              ∃ P', r.1 34 = w P' ∧ P' ≤ hay.size ∧
                LitFindState (litFindNeedle ctx.toList) hay.toList P' (r.1 33) ∧
                (r.1 33 = 0xfffffffffffffffe#64 → hay.size < P' + N + 7)))
          ?_
        · exact fm_loop1_run hv hctx hL hNeq hN1 hN hfit (zVal := zVal)
            (by fm_fix_upd hf)
            (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h34]; rfl)
            (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; rfl)
            hz_iff
            (by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact Or.inl ⟨h33, hnone⟩)
        · intro e1 m1 g1 ⟨hm1, hf1, h34_1, hst1⟩
          subst hm1
          run_src
          left
          simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
            Bool.false_eq_true, hf1.s8, h34_1]
          refine ⟨trivial, trivial, by fm_fix_upd hf1, ?_, ?_⟩
          · simp [P, w, BitVec.ofNat_add, Nat.mul_add]
          · simpa [P, Nat.mul_add] using hst1
      · rename_i hznz
        have hz0 : zVal = 0#64 := by
          cases h : (zVal == 0#64)
          · have hne : (zVal != 0#64) = true := by simp [bne, h]
            exact False.elim (hznz hne)
          · exact beq_iff_eq.mp h
        left
        simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
          Bool.false_eq_true, hf.s8, h34, h33]
        refine ⟨trivial, trivial, by fm_fix_upd hf, ?_, ?_⟩
        · simp [P, w, BitVec.ofNat_add, Nat.mul_add]
        · refine Or.inl ⟨rfl, fun i hi => ?_⟩
          by_cases hil : i < P
          · exact hnone i hil
          · intro hmatch
            have hj : i - P < 8 := by omega
            have hiP : P + (i - P) = i := by omega
            have h1 := hmatch.2 0 (by rw [fm_needle_len hctx (by omega)]; omega)
            have h2 := hmatch.2 (N - 1) (by rw [fm_needle_len hctx (by omega)]; omega)
            have h1' : hay.toList[P + (i - P)]'(by simp; omega) = b1 := by simpa [hiP] using h1
            have h2' : hay.toList[P + (i - P) + (N - 1)]'(by simp; omega) = b2 := by
              simpa [hiP] using h2
            have hc := (hz_iff (i - P) hj).mpr ⟨h1', h2'⟩
            rw [hz0] at hc
            simp at hc
  · have hsle : BitVec.sle 0#64 (env 33) = true := by rw [h33]; exact sle_zero_w (by omega)
    right
    simp only [hsle, Bool.or_true, ↓reduceIte]
    exact ⟨trivial, trivial, by fm_fix_upd hf, P, h34, hPle,
      Or.inr ⟨idx, hidx, h33, hmatch, hmin⟩,
      fun hneg => False.elim (w_ne_neg2 (by omega) (h33.symm.trans hneg))⟩

private theorem fm_loop0_run (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72) (hrcx : regs .rcx = w hay.size) (hL : hay.size ≤ 65536)
    {N : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN1 : 1 ≤ N) (hN : N ≤ 64)
    {env : SEnv} {g : Gh}
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h32 : env 32 = w (hay.size / 8)) (h33 : env 33 = 0xfffffffffffffffe#64) (h34 : env 34 = 0#64) :
    let res := loopRes (call regs stk ctx hay) 32 35 loop0 env ⟨memOf (call regs stk ctx hay)⟩ g
    res.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
    LitFindFirstMatchFix regs ctx N res.1 ∧
    ∃ P, res.1 34 = w P ∧ P ≤ hay.size ∧
      LitFindState (litFindNeedle ctx.toList) hay.toList P (res.1 33) ∧
      (res.1 33 = 0xfffffffffffffffe#64 → hay.size < P + N + 7) := by
  refine loop_brk
    (fun it e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
      e 35 = w it ∧ e 34 = w (8 * it) ∧
      LitFindState (litFindNeedle ctx.toList) hay.toList (8 * it) (e 33))
    (fun e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
      ∃ P, e 34 = w P ∧ P ≤ hay.size ∧
        LitFindState (litFindNeedle ctx.toList) hay.toList P (e 33) ∧
        (e 33 = 0xfffffffffffffffe#64 → hay.size < P + N + 7))
    (N := hay.size / 8) (by rw [h32]; exact w_toNat _ (by omega))
    (fun it e m g0 hit ⟨hm, f, _, h34', hst⟩ => by
      subst hm
      have hb := fm_loop0_body hv hctx hrcx hL hNeq hN1 hN hit (g := g0) f h34' hst
      rcases hev : evalG (call regs stk ctx hay) loop0 e ⟨memOf (call regs stk ctx hay)⟩ g0 with
        ⟨e1, m1, c1, g1⟩
      rw [hev] at hb
      dsimp only at hb
      rcases hb with ⟨hc, hm1, f1, h34_1, hst1⟩ | ⟨hb1, hm1, f1, hrest⟩
      · subst hc
        simp only [stepG, hev]
        refine Or.inl ⟨trivial, hm1, by fm_fix_upd f1, ?_, ?_, ?_⟩
        · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w, BitVec.ofNat_add]
        · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34_1]
        · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hst1
      · subst hb1
        simp only [stepG, hev]
        exact Or.inr ⟨trivial, hm1, f1, hrest⟩)
    (fun e m _ ⟨hm, f, _, h34', hst⟩ =>
      ⟨hm, f, 8 * (hay.size / 8), h34', by omega, hst, fun _ => by omega⟩)
    ⟨rfl, by fm_fix_upd hf, by simp [upd_apply, w],
      by simp [upd_apply, h34, w],
      Or.inl ⟨by simp [upd_apply, h33], fun i hi => by omega⟩⟩

/-! ### Loop 3: scalar tail loop (`0..64`, breaks by `t ≤ 7`) -/

private theorem fm_loop3_body (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72) (hrcx : regs .rcx = w hay.size) (hL : hay.size ≤ 65536)
    {N P0 t : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN1 : 1 ≤ N) (hN : N ≤ 64)
    {env : SEnv} {g : Gh}
    (hf : LitFindFirstMatchFix regs ctx N env)
    (hinv :
      (env 33 = 0xfffffffffffffffe#64 ∧ env 34 = w (P0 + t) ∧ P0 + t ≤ hay.size ∧
        hay.size < P0 + N + 7 ∧ t ≤ 7 ∧
        ∀ i < P0 + t, ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i) ∨
      (∃ idx, idx < hay.size ∧ env 33 = w idx ∧
        litFindMatchAt (litFindNeedle ctx.toList) hay.toList idx ∧
        ∀ i < idx, ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i)) :
    let r := evalG (call regs stk ctx hay) loop3 env ⟨memOf (call regs stk ctx hay)⟩ g
    (r.2.2.1 = .cont ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧
      ((r.1 33 = 0xfffffffffffffffe#64 ∧ r.1 34 = w (P0 + (t + 1)) ∧ P0 + (t + 1) ≤ hay.size ∧
          hay.size < P0 + N + 7 ∧ t + 1 ≤ 7 ∧
          ∀ i < P0 + (t + 1), ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i) ∨
        (∃ idx, idx < hay.size ∧ r.1 33 = w idx ∧
          litFindMatchAt (litFindNeedle ctx.toList) hay.toList idx ∧
          ∀ i < idx, ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i))) ∨
    (r.2.2.1 = .brk ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N r.1 ∧
      LitFindFinal (litFindNeedle ctx.toList) hay.toList (r.1 33)) := by
  dsimp only
  rw [← evalListG_single]
  unfold loop3
  run_src
  simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
    Bool.false_eq_true, hf.s3, hf.s4, hf.s16, hrcx, flag_or, flag_ne]
  rcases hinv with ⟨h33, h34, hPle, hgap, ht7, hnone⟩ | ⟨idx, hidx, h33, hmatch, hmin⟩
  · have hsle : BitVec.sle 0#64 (env 33) = false := by rw [h33]; exact sle_zero_neg2
    have hadd : w (P0 + t) + w N = w (P0 + t + N) := by simp [w, BitVec.ofNat_add]
    have hult : BitVec.ult (w hay.size) (w (P0 + t) + w N) = decide (hay.size < P0 + t + N) := by
      rw [hadd, ult_w (by omega) (by omega)]
    simp only [h34, hsle, hult, Bool.or_false]
    by_cases hpast : hay.size < P0 + t + N
    · right
      simp only [hpast, decide_true, ↓reduceIte]
      refine ⟨trivial, trivial, by fm_fix_upd hf, Or.inl ⟨h33, fun i hi => ?_⟩⟩
      by_cases hil : i < P0 + t
      · exact hnone i hil hi
      · have hlen := hi.1
        rw [fm_needle_len hctx (by omega)] at hlen
        simp only [Array.length_toList] at hlen
        omega
    · have hfit : P0 + t + N ≤ hay.size := by omega
      simp only [hpast, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine el_loop_out
        (fun e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
          e 34 = w (P0 + t) ∧ e 33 = 0xfffffffffffffffe#64 ∧
          ((e 81 = 1#64 ∧ litFindMatchAt (litFindNeedle ctx.toList) hay.toList (P0 + t)) ∨
            (e 81 = 0#64 ∧ ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList (P0 + t))))
        ?_
        (fun r =>
          (r.2.2.1 = .cont ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
            LitFindFirstMatchFix regs ctx N r.1 ∧
            ((r.1 33 = 0xfffffffffffffffe#64 ∧ r.1 34 = w (P0 + (t + 1)) ∧ P0 + (t + 1) ≤ hay.size ∧
                hay.size < P0 + N + 7 ∧ t + 1 ≤ 7 ∧
                ∀ i < P0 + (t + 1), ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i) ∨
              (∃ idx, idx < hay.size ∧ r.1 33 = w idx ∧
                litFindMatchAt (litFindNeedle ctx.toList) hay.toList idx ∧
                ∀ i < idx, ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i))) ∨
          (r.2.2.1 = .brk ∧ r.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
            LitFindFirstMatchFix regs ctx N r.1 ∧
            LitFindFinal (litFindNeedle ctx.toList) hay.toList (r.1 33)))
        ?_
      · exact fm_loop4_run hv hctx hNeq hN hfit (foundVal := 0xfffffffffffffffe#64)
          (by fm_fix_upd hf)
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h34])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h33])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true])
      · intro e4 m4 g4 ⟨hm4, hf4, h34_4, h33_4, h81_4⟩
        subst hm4
        run_src
        left
        rcases h81_4 with ⟨h81_1, hmatchP⟩ | ⟨h81_0, hnoP⟩
        · simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
            Bool.false_eq_true, hf4.s5, h81_1, one_ne, h34_4]
          exact ⟨trivial, trivial, by fm_fix_upd hf4,
            Or.inr ⟨P0 + t, by omega, rfl, hmatchP, hnone⟩⟩
        · have hne01 : ((0#64 : W) == 1#64) = false := rfl
          simp only [evalScalarBinOp, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte,
            Bool.false_eq_true, hf4.s5, h81_0, hne01, zero_ne, h34_4, h33_4]
          refine ⟨trivial, trivial, by fm_fix_upd hf4, Or.inl ⟨trivial, ?_, by omega, hgap, by omega, fun i hi => ?_⟩⟩
          · simp [w, BitVec.ofNat_add, BitVec.add_assoc]
          · by_cases hil : i < P0 + t
            · exact hnone i hil
            · have hi_eq : i = P0 + t := by omega
              subst hi_eq
              exact hnoP
  · have hsle : BitVec.sle 0#64 (env 33) = true := by rw [h33]; exact sle_zero_w (by omega)
    right
    simp only [hsle, Bool.or_true, ↓reduceIte]
    exact ⟨trivial, trivial, by fm_fix_upd hf, Or.inr ⟨idx, h33, hmatch, hmin⟩⟩

private theorem fm_loop3_run (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72) (hrcx : regs .rcx = w hay.size) (hL : hay.size ≤ 65536)
    {N P0 : Nat} (hNeq : N = (litFindReadU64Le ctx.toList).toNat)
    (hN1 : 1 ≤ N) (hN : N ≤ 64) (hP0 : P0 ≤ hay.size)
    {env : SEnv} {g : Gh}
    (hf : LitFindFirstMatchFix regs ctx N env)
    (h34 : env 34 = w P0)
    (hst : LitFindState (litFindNeedle ctx.toList) hay.toList P0 (env 33))
    (hgap : env 33 = 0xfffffffffffffffe#64 → hay.size < P0 + N + 7) :
    let res := loopRes (call regs stk ctx hay) 9 76 loop3 env ⟨memOf (call regs stk ctx hay)⟩ g
    res.2.1 = ⟨memOf (call regs stk ctx hay)⟩ ∧
    LitFindFinal (litFindNeedle ctx.toList) hay.toList (res.1 33) := by
  have h0_inv :
      (env 33 = 0xfffffffffffffffe#64 ∧ env 34 = w (P0 + 0) ∧ P0 + 0 ≤ hay.size ∧
        hay.size < P0 + N + 7 ∧ 0 ≤ 7 ∧
        ∀ i < P0 + 0, ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i) ∨
      (∃ idx, idx < hay.size ∧ env 33 = w idx ∧
        litFindMatchAt (litFindNeedle ctx.toList) hay.toList idx ∧
        ∀ i < idx, ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i) := by
    rcases hst with ⟨h33, hnone⟩ | ⟨idx, hidx, h33, hmatch, hmin⟩
    · exact Or.inl ⟨h33, by simpa using h34, by omega, hgap h33, by omega, by simpa using hnone⟩
    · exact Or.inr ⟨idx, by omega, h33, hmatch, hmin⟩
  have hres :
      (loopRes (call regs stk ctx hay) 9 76 loop3 env ⟨memOf (call regs stk ctx hay)⟩ g).2.1 =
        ⟨memOf (call regs stk ctx hay)⟩ ∧
      LitFindFirstMatchFix regs ctx N
        (loopRes (call regs stk ctx hay) 9 76 loop3 env ⟨memOf (call regs stk ctx hay)⟩ g).1 ∧
      LitFindFinal (litFindNeedle ctx.toList) hay.toList
        ((loopRes (call regs stk ctx hay) 9 76 loop3 env ⟨memOf (call regs stk ctx hay)⟩ g).1 33) := by
    refine loop_brk
      (fun t e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
        e 76 = w t ∧
        ((e 33 = 0xfffffffffffffffe#64 ∧ e 34 = w (P0 + t) ∧ P0 + t ≤ hay.size ∧
            hay.size < P0 + N + 7 ∧ t ≤ 7 ∧
            ∀ i < P0 + t, ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i) ∨
          (∃ idx, idx < hay.size ∧ e 33 = w idx ∧
            litFindMatchAt (litFindNeedle ctx.toList) hay.toList idx ∧
            ∀ i < idx, ¬ litFindMatchAt (litFindNeedle ctx.toList) hay.toList i)))
      (fun e m _ => m = ⟨memOf (call regs stk ctx hay)⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
        LitFindFinal (litFindNeedle ctx.toList) hay.toList (e 33))
      (N := 64) (by rw [hf.s9]; rfl)
      (fun t e m g0 _ ⟨hm, f, _, hinv⟩ => by
        subst hm
        have hb := fm_loop3_body hv hctx hrcx hL hNeq hN1 hN (g := g0) f hinv
        rcases hev : evalG (call regs stk ctx hay) loop3 e ⟨memOf (call regs stk ctx hay)⟩ g0 with
          ⟨e1, m1, c1, g1⟩
        rw [hev] at hb
        dsimp only at hb
        rcases hb with ⟨hc, hm1, f1, hinv1⟩ | ⟨hb1, hm1, f1, hfin1⟩
        · subst hc
          simp only [stepG, hev]
          refine Or.inl ⟨trivial, hm1, by fm_fix_upd f1, ?_, ?_⟩
          · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w, BitVec.ofNat_add]
          · rcases hinv1 with ⟨h33', h34', hP', hg', ht', hno'⟩ | ⟨idx, hidx, h33', hm', hmin'⟩
            · exact Or.inl ⟨by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h33'],
                by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h34'],
                hP', hg', ht', hno'⟩
            · exact Or.inr ⟨idx, hidx,
                by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h33'],
                hm', hmin'⟩
        · subst hb1
          simp only [stepG, hev]
          exact Or.inr ⟨trivial, hm1, f1, hfin1⟩)
      (fun e m _ ⟨hm, f, _, hinv⟩ => by
        refine ⟨hm, f, ?_⟩
        rcases hinv with ⟨_, _, _, _, ht7, _⟩ | ⟨idx, _, h33, hmatch, hmin⟩
        · omega
        · exact Or.inr ⟨idx, h33, hmatch, hmin⟩)
      ⟨rfl, by fm_fix_upd hf, by simp [upd_apply, w], by
        rcases h0_inv with ⟨h33, h34', hP0', hg', ht0, hno⟩ | ⟨idx, hidx, h33, hm, hmin⟩
        · exact Or.inl ⟨by simp [upd_apply, h33], by simp [upd_apply, h34'], hP0', hg', ht0, hno⟩
        · exact Or.inr ⟨idx, hidx, by simp [upd_apply, h33], hm, hmin⟩⟩
  exact ⟨hres.1, hres.2.2⟩

/-! ### Top-level source program functional correctness -/

private theorem litFindFinal_eq_abi {needle haystack : List UInt8} {found : W}
    (hne : 1 ≤ needle.length) (hfin : LitFindFinal needle haystack found) :
    found = match firstMatchOption needle haystack with
      | some i => BitVec.ofNat 64 i
      | none => BitVec.ofInt 64 (-2) := by
  rcases hfin with ⟨hneg2, hnone⟩ | ⟨idx, hidx, hmatch, hmin⟩
  · have ho : firstMatchOption needle haystack = none :=
      (firstMatchOption_eq_none_iff hne).mpr hnone
    rw [ho, hneg2]
    rfl
  · have ho : firstMatchOption needle haystack = some idx :=
      (firstMatchOption_eq_some_iff hne).mpr ⟨hmatch, hmin⟩
    rw [ho, hidx]

/-- Exact functional correctness of `evalG` on `NobleLitFindSource.source.body`:
for EVERY valid call with `ctx.size = 72` and `(regs .rcx).toNat = hay.size`, the return slot `14`
equals `litFindAbiSpec ctx.toList hay.toList (regs .rdx)` and memory is unchanged. -/
theorem lit_find_source_evalG_spec
    (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    let a := call regs stk ctx hay
    let res := evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩
    res.1 source.retSlot = litFindAbiSpec ctx.toList hay.toList (regs .rdx) ∧
    res.2.1 = ⟨memOf a⟩ := by
  have hrcx' : regs .rcx = w hay.size := by
    apply BitVec.eq_of_toNat_eq
    rw [hrcx, w_toNat _ (by have := (regs .rcx).isLt; omega)]
  intro a
  dsimp only
  rw [← evalListG_single]
  unfold source
  dsimp only
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
    evalScalarBinOp, X86_64CallLinkSem.initSlotEnv, hrcx', flag_ne]
  by_cases hop : regs .rdx = 1#64
  · simp only [hop, beq_self_eq_true, ↓reduceIte]
    unfold branch0
    run_src
    simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      evalScalarBinOp, X86_64CallLinkSem.initSlotEnv, hrcx', flag_and, flag_ne]
    generalize hnl_def : readLoadWidth (memOf a) (regs .rdi + 0#64) LoadWidth.u64 = nl
    have hnl_eq : nl = litFindReadU64Le ctx.toList := by
      rw [← hnl_def]; exact readU64_ctx_eq hv hctx
    let N := nl.toNat
    have hlen64 : hay.size < 2 ^ 64 := by have := (regs .rcx).isLt; omega
    have hule1 : BitVec.ule (w hay.size) 0x10000#64 = decide (hay.size ≤ 65536) := by
      simp only [BitVec.ule, w_toNat _ hlen64, show (0x10000#64 : W).toNat = 65536 from rfl]
    have hule2 : BitVec.ule 1#64 nl = decide (1 ≤ N) := by
      simp only [BitVec.ule, show (1#64 : W).toNat = 1 from rfl]; rfl
    have hule3 : BitVec.ule nl 0x40#64 = decide (N ≤ 64) := by
      simp only [BitVec.ule, show (0x40#64 : W).toNat = 64 from rfl]; rfl
    rw [hule1, hule2, hule3]
    by_cases hbounds : hay.size ≤ 65536 ∧ 1 ≤ N ∧ N ≤ 64
    · obtain ⟨hL, hN1, hN⟩ := hbounds
      have hcond : (decide (hay.size ≤ 65536) && decide (1 ≤ N) && decide (N ≤ 64)) = true := by
        simp [hL, hN1, hN]
      simp only [hcond, ↓reduceIte]
      unfold branch1
      run_src
      simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
        evalScalarBinOp, X86_64CallLinkSem.initSlotEnv, hrcx', readLoadWidth]
      have hnl : nl = w N := by
        apply BitVec.eq_of_toNat_eq
        rw [w_toNat _ nl.isLt]
      have hNeq : N = (litFindReadU64Le ctx.toList).toNat := by simp [N, hnl_eq]
      have hread8 : readU8Bv (memOf a) (regs .rdi + 8#64) = (ctx.toList.getD 8 0).toBitVec := by
        unfold readU8Bv
        rw [show (8#64 : W) = w 8 from rfl, memOf_ctx hv (by omega)]
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hctx] : 8 < ctx.toList.length)]
      have hreadLast : readU8Bv (memOf a) (regs .rdi + (nl + 7#64)) =
          (ctx.toList.getD (N + 7) 0).toBitVec := by
        unfold readU8Bv
        rw [show nl + 7#64 = w (N + 7) by rw [hnl]; simp [w, BitVec.ofNat_add],
          memOf_ctx hv (by omega)]
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hctx]; omega : N + 7 < ctx.toList.length)]
      have hwords : w hay.size >>> ((3#64 : W).toNat % 64) = w (hay.size / 8) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, w_toNat _ (by omega : hay.size < 2^64),
          w_toNat _ (by omega : hay.size / 8 < 2^64), show (3#64 : W).toNat = 3 from rfl,
          show 3 % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl]
      refine el_loop_out
        (fun e m _ => m = ⟨memOf a⟩ ∧ LitFindFirstMatchFix regs ctx N e ∧
          ∃ P, e 34 = w P ∧ P ≤ hay.size ∧
            LitFindState (litFindNeedle ctx.toList) hay.toList P (e 33) ∧
            (e 33 = 0xfffffffffffffffe#64 → hay.size < P + N + 7))
        ?_
        (fun r => r.1 14 = litFindAbiSpec ctx.toList hay.toList 1#64 ∧ r.2.1 = ⟨memOf a⟩)
        ?_
      · refine fm_loop0_run hv hctx hrcx' hL hNeq hN1 hN ?_
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hwords])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true])
          (by simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true])
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
            X86_64CallLinkSem.initSlotEnv, litFindSwarLo7, litFindSwarAll]
        · exact hrcx'.symm
        · exact hnl
        · rw [hread8]; rfl
        · rw [hreadLast]; rfl
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, w_toNat _ (show N - 1 < 2^64 by omega),
            show (1#64 : W).toNat = 1 from rfl]
          omega
        · by_cases h2 : 2 ≤ N
          · have hu : BitVec.ule 2#64 nl = true := by
              simp only [BitVec.ule, show (2#64 : W).toNat = 2 from rfl, decide_eq_true_eq]
              exact h2
            rw [hu]
            simp only [↓reduceIte, BitVec.mul_one]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, w_toNat _ (show N - 2 < 2^64 by omega),
              show (2#64 : W).toNat = 2 from rfl]
            omega
          · have hu : BitVec.ule 2#64 nl = false := by
              simp only [BitVec.ule, show (2#64 : W).toNat = 2 from rfl, decide_eq_false_iff_not]
              exact h2
            rw [hu, show N - 2 = 0 by omega]
            simp only [Bool.false_eq_true, ↓reduceIte, BitVec.mul_zero]
      · intro e0 m0 g0 ⟨hm0, hf0, P0, h34_0, hP0, hst0, hgap0⟩
        subst hm0
        refine el_loop_out
          (fun e m _ => m = ⟨memOf a⟩ ∧ LitFindFinal (litFindNeedle ctx.toList) hay.toList (e 33))
          (fm_loop3_run hv hctx hrcx' hL (P0 := P0) hNeq hN1 hN hP0 hf0 h34_0 hst0 hgap0)
          (fun r => r.1 14 = litFindAbiSpec ctx.toList hay.toList 1#64 ∧ r.2.1 = ⟨memOf a⟩)
          ?_
        intro e3 m3 g3 ⟨hm3, hfin3⟩
        subst hm3
        run_src
        simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
        refine ⟨?_, trivial⟩
        have hspec : litFindAbiSpec ctx.toList hay.toList 1#64 =
            match firstMatchOption (litFindNeedle ctx.toList) hay.toList with
            | some i => BitVec.ofNat 64 i
            | none => BitVec.ofInt 64 (-2) := by
          unfold litFindAbiSpec
          have hnot : ¬ (65536 < hay.size ∨ (litFindReadU64Le ctx.toList).toNat = 0 ∨
              64 < (litFindReadU64Le ctx.toList).toNat) := by omega
          simp [hnot]
        rw [hspec]
        exact litFindFinal_eq_abi (by rw [fm_needle_len hctx (by omega)]; omega) hfin3
    · have hcond : (decide (hay.size ≤ 65536) && decide (1 ≤ N) && decide (N ≤ 64)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, upd_apply, beq_self_eq_true]
      refine ⟨?_, trivial⟩
      unfold litFindAbiSpec
      have hbad : 65536 < hay.size ∨ (litFindReadU64Le ctx.toList).toNat = 0 ∨
          64 < (litFindReadU64Le ctx.toList).toNat := by
        have hNeq : N = (litFindReadU64Le ctx.toList).toNat := by simp [N, hnl_eq]
        omega
      simp [hbad]
  · have hbf : (regs .rdx == 1#64) = false := beq_eq_false_iff_ne.mpr hop
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, el_nop, el_nil]
    refine ⟨?_, trivial⟩
    unfold litFindAbiSpec
    simp [hop]

/-- Universal source-level correctness of `NobleLitFindSource.source` under `evalSWBreakProg`:
for EVERY valid call (`ctx.size = 72`, `(regs .rcx).toNat = hay.size`, arbitrary `op`, arbitrary
`ctx` and `hay` bytes), `evalSWBreakProg` returns the exact `litFindAbiSpec` value and leaves
source memory unchanged. -/
theorem lit_find_source_first_match
    (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    let a := call regs stk ctx hay
    let res := evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
      (memOf a)
    res.1 = litFindAbiSpec ctx.toList hay.toList (regs .rdx) ∧ res.2 = memOf a := by
  intro a res
  have hspec := lit_find_source_evalG_spec hv hctx hrcx
  have hag := evalG_agree a source.body
    (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
    ⟨memOf a⟩ ⟨fun _ => false, true⟩
  simp only [res, evalSWBreakProg, a, call] at hag ⊢
  rw [hag]
  exact ⟨hspec.1, congrArg World.mem hspec.2⟩

end SourceProof

/-! ## 5. End-to-End Native x86-64 First-Match Theorems -/

/-- Exact byte length of the verified regalloc-lowered native x86-64 `literal_find` image. -/
theorem lit_find_image_len : (imageBytes layout.image).length = 1026 := by
  decide +kernel

/-- End-to-end native x86-64 first-match correctness for `NobleLitFindBytes.image` (`1,026 B`):
for EVERY valid call (`ctx.size = 72`, `(regs .rcx).toNat = hay.size`, arbitrary `op`, `ctx`, `hay`),
native execution strictly binds the `1,026 B` image, halts within its computable fragment and
inclusive native-instruction bounds, restores `rsp` and all callee-saved registers, preserves
read-only `ctx` and `hay` byte-for-byte, and returns the exact first-match index (or `-2`/`-1`/`-44`
per ABI) in `RAX`. -/
theorem lit_find_first_match_native_run {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    let a := call regs stk ctx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let expected := litFindAbiSpec ctx.toList hay.toList (regs .rdx)
    (imageBytes layout.image).length = 1026 ∧
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout S ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout S ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = expected ∧
      u.r .rsp = a.sp + 8 ∧
      u.r .rbx = a.regs .rbx ∧
      u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧
      u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧
      u.r .r15 = a.regs .r15 ∧
      (∀ p o, locate a.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem a u.heap p = callerVisibleMem a a.heap0 p) ∧
      (∀ k (hk : k < ctx.size), callerVisibleMem a u.heap (regs .rdi + w k) = some ctx[k]) ∧
      (∀ k (hk : k < hay.size), callerVisibleMem a u.heap (regs .rsi + w k) = some hay[k]) := by
  intro a S expected
  obtain ⟨hib, u, insns, hexec, hrun, hinsns, ret⟩ := find_run hv hctx hrcx
  have hsrc := lit_find_source_first_match hv hctx hrcx
  refine ⟨lit_find_image_len, hib, u, insns, hexec, hrun, hinsns,
    ret.ok, ret.ret, ?_, ret.rsp, ret.rbx, ret.rbp, ret.r12, ret.r13, ret.r14, ret.r15,
    ret.mem.ro_heap, ?_, ?_⟩
  · rw [ret.rax, hsrc.1]
  · intro k hk
    rw [ret.mem.ro_heap (regs .rdi + w k) k (locate_ctx hv hk), callerVisibleMem_ctx0 hv hk]
  · intro k hk
    rw [ret.mem.ro_heap (regs .rsi + w k) (ctx.size + k) (locate_hay hv hk),
      callerVisibleMem_hay0 hv hk]

/-- Direct first-match search corollary for well-formed search requests
(`op = 1#64`, `hay.size ≤ 65536`, `1 ≤ nlen ≤ 64`): `RAX` holds `BitVec.ofNat 64 idx` where `idx`
is the unique minimal match index when a match exists, or `BitVec.ofInt 64 (-2)` when none exists. -/
theorem lit_find_first_match_native_search_run {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true)
    (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size)
    (hop : regs .rdx = 1#64)
    (hL : hay.size ≤ 65536)
    (hN1 : 1 ≤ (litFindReadU64Le ctx.toList).toNat)
    (hN : (litFindReadU64Le ctx.toList).toNat ≤ 64) :
    let a := call regs stk ctx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let needle := litFindNeedle ctx.toList
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      ((firstMatchIndex needle hay.toList < hay.size ∧
        u.r .rax = BitVec.ofNat 64 (firstMatchIndex needle hay.toList) ∧
        litFindMatchAt needle hay.toList (firstMatchIndex needle hay.toList) ∧
        ∀ k < firstMatchIndex needle hay.toList, ¬ litFindMatchAt needle hay.toList k) ∨
       (firstMatchIndex needle hay.toList = hay.size ∧
        u.r .rax = BitVec.ofInt 64 (-2) ∧
        ∀ k, ¬ litFindMatchAt needle hay.toList k)) := by
  intro a S needle
  obtain ⟨_, hib, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    lit_find_first_match_native_run hv hctx hrcx
  have hne : 1 ≤ needle.length := by rw [fm_needle_len hctx hN]; exact hN1
  have habi : litFindAbiSpec ctx.toList hay.toList (regs .rdx) =
      match firstMatchOption needle hay.toList with
      | some i => BitVec.ofNat 64 i
      | none => BitVec.ofInt 64 (-2) := by
    unfold litFindAbiSpec
    have hnot : ¬ (65536 < hay.size ∨ (litFindReadU64Le ctx.toList).toNat = 0 ∨
        64 < (litFindReadU64Le ctx.toList).toNat) := by omega
    simp [hop, hnot, needle]
  rw [habi] at hrax
  refine ⟨hib, u, insns, hexec, hinsns, ?_⟩
  rcases firstMatchIndex_spec needle hay.toList hne with ⟨hlt, hmatch, hmin⟩ | ⟨heq, hnone⟩
  · left
    have hlt' : firstMatchIndex needle hay.toList < hay.size := by simpa using hlt
    have hopt : firstMatchOption needle hay.toList = some (firstMatchIndex needle hay.toList) := by
      simp [firstMatchOption, hlt']
    rw [hopt] at hrax
    exact ⟨hlt', hrax, hmatch, hmin⟩
  · right
    have heq' : firstMatchIndex needle hay.toList = hay.size := by simpa using heq
    have hopt : firstMatchOption needle hay.toList = none := by
      simp [firstMatchOption, heq']
    rw [hopt] at hrax
    exact ⟨heq', hrax, hnone⟩

/-! ## 6. Constructive Non-Vacuity Witnesses & Refusal Controls -/

/-- Build a 72-byte context buffer with 64-bit LE needle length `nlen` and needle bytes. -/
def litFindWitnessCtx (nlen : Nat) (needle : List UInt8) : Array UInt8 :=
  let hdr : List UInt8 := [
    UInt8.ofNat (nlen % 256),
    UInt8.ofNat ((nlen / 256) % 256),
    0, 0, 0, 0, 0, 0
  ]
  let body := (needle ++ List.replicate 64 0).take 64
  (hdr ++ body).toArray

/-- Concrete SysV register file with disjoint `ctx` (`0x10000`), `hay` (`0x20000`), and aligned
stack (`0x80008`), plus distinct callee-saved sentinel values. -/
def litFindWitnessRegs (op : W) (len : Nat) : RegFile := fun r =>
  match r with
  | .rdi => 0x10000#64
  | .rsi => 0x20000#64
  | .rdx => op
  | .rcx => w len
  | .rsp => 0x80008#64
  | .rbx => 0xb0#64
  | .rbp => 0xb1#64
  | .r12 => 0xb2#64
  | .r13 => 0xb3#64
  | .r14 => 0xb4#64
  | .r15 => 0xb5#64
  | _ => 0#64

def litFindWitnessStk : Mem := fun _ => 0x55

private theorem litFindWitness_valid {ctx hay : Array UInt8} {op : W}
    (hctx : ctx.size = 72) (hhay : hay.size ≤ 70000) :
    valid layout (call (litFindWitnessRegs op hay.size) litFindWitnessStk ctx hay) = true := by
  have hfr : layout.frame = 144 := rfl
  simp only [valid, call, total, disjoint, apart, Call.sp, litFindWitnessRegs, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Array.size_append, Array.size_map, hctx, hfr]
  have h1 : (0x10000#64 : W).toNat = 65536 := rfl
  have h2 : (0x20000#64 : W).toNat = 131072 := rfl
  have h3 : (0x80008#64 : W).toNat = 524296 := rfl
  rw [h1, h2, h3]
  omega

/-- Witness 1 (SWAR loop hit): needle `[98, 99, 100]` ("bcd") in a 20-byte haystack matches at
offset `10` (second 8-byte SWAR iteration `P = 8`, lane `k = 2`), with a false candidate `"bxd"`
at offset `1` rejected by `loop2`. -/
def witnessSwarCtx : Array UInt8 := litFindWitnessCtx 3 [98, 99, 100]
def witnessSwarHay : Array UInt8 :=
  #[97, 98, 120, 100, 97, 97, 97, 97, 97, 97, 98, 99, 100, 97, 97, 97, 97, 97, 97, 97]

theorem witness_swar_loop_found :
    let regs := litFindWitnessRegs 1#64 witnessSwarHay.size
    let a := call regs litFindWitnessStk witnessSwarCtx witnessSwarHay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    valid layout a = true ∧
    firstMatchIndex (litFindNeedle witnessSwarCtx.toList) witnessSwarHay.toList = 10 ∧
    litFindAbiSpec witnessSwarCtx.toList witnessSwarHay.toList 1#64 = 10#64 ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      u.r .rax = 10#64 := by
  have hv : valid layout (call (litFindWitnessRegs 1#64 witnessSwarHay.size) litFindWitnessStk
      witnessSwarCtx witnessSwarHay) = true :=
    litFindWitness_valid (by decide) (by decide)
  have hspec : firstMatchIndex (litFindNeedle witnessSwarCtx.toList) witnessSwarHay.toList = 10 ∧
      litFindAbiSpec witnessSwarCtx.toList witnessSwarHay.toList 1#64 = 10#64 := by decide
  obtain ⟨_, _, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    lit_find_first_match_native_run hv (by decide) (by decide)
  exact ⟨hv, hspec.1, hspec.2, u, insns, hexec, hinsns, hrax.trans hspec.2⟩

/-- Witness 2 (Scalar tail hit after SWAR): needle `[98, 99]` ("bc") at offset `10` in a 12-byte
haystack (`P = 0` covered by SWAR, `P = 8..10` covered by `loop3` scalar tail). -/
def witnessTailCtx : Array UInt8 := litFindWitnessCtx 2 [98, 99]
def witnessTailHay : Array UInt8 := #[97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 99]

theorem witness_scalar_tail_found :
    let regs := litFindWitnessRegs 1#64 witnessTailHay.size
    let a := call regs litFindWitnessStk witnessTailCtx witnessTailHay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    valid layout a = true ∧
    firstMatchIndex (litFindNeedle witnessTailCtx.toList) witnessTailHay.toList = 10 ∧
    litFindAbiSpec witnessTailCtx.toList witnessTailHay.toList 1#64 = 10#64 ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      u.r .rax = 10#64 := by
  have hv : valid layout (call (litFindWitnessRegs 1#64 witnessTailHay.size) litFindWitnessStk
      witnessTailCtx witnessTailHay) = true :=
    litFindWitness_valid (by decide) (by decide)
  have hspec : firstMatchIndex (litFindNeedle witnessTailCtx.toList) witnessTailHay.toList = 10 ∧
      litFindAbiSpec witnessTailCtx.toList witnessTailHay.toList 1#64 = 10#64 := by decide
  obtain ⟨_, _, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    lit_find_first_match_native_run hv (by decide) (by decide)
  exact ⟨hv, hspec.1, hspec.2, u, insns, hexec, hinsns, hrax.trans hspec.2⟩

/-- Witness 3 (Not found): needle `[122, 122]` ("zz") absent from a 20-byte haystack (`loop0` +
`loop3` both exhaust cleanly and return `-2`). -/
def witnessNotFoundCtx : Array UInt8 := litFindWitnessCtx 2 [122, 122]
def witnessNotFoundHay : Array UInt8 :=
  #[97, 98, 99, 100, 97, 98, 99, 100, 97, 98, 99, 100, 97, 98, 99, 100, 97, 98, 99, 100]

theorem witness_not_found :
    let regs := litFindWitnessRegs 1#64 witnessNotFoundHay.size
    let a := call regs litFindWitnessStk witnessNotFoundCtx witnessNotFoundHay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    valid layout a = true ∧
    firstMatchIndex (litFindNeedle witnessNotFoundCtx.toList) witnessNotFoundHay.toList =
      witnessNotFoundHay.size ∧
    firstMatchOption (litFindNeedle witnessNotFoundCtx.toList) witnessNotFoundHay.toList = none ∧
    litFindAbiSpec witnessNotFoundCtx.toList witnessNotFoundHay.toList 1#64 = BitVec.ofInt 64 (-2) ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      u.r .rax = BitVec.ofInt 64 (-2) := by
  have hv : valid layout (call (litFindWitnessRegs 1#64 witnessNotFoundHay.size) litFindWitnessStk
      witnessNotFoundCtx witnessNotFoundHay) = true :=
    litFindWitness_valid (by decide) (by decide)
  have hspec :
      firstMatchIndex (litFindNeedle witnessNotFoundCtx.toList) witnessNotFoundHay.toList =
        witnessNotFoundHay.size ∧
      firstMatchOption (litFindNeedle witnessNotFoundCtx.toList) witnessNotFoundHay.toList = none ∧
      litFindAbiSpec witnessNotFoundCtx.toList witnessNotFoundHay.toList 1#64 =
        BitVec.ofInt 64 (-2) := by decide
  obtain ⟨_, _, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    lit_find_first_match_native_run hv (by decide) (by decide)
  exact ⟨hv, hspec.1, hspec.2.1, hspec.2.2, u, insns, hexec, hinsns, hrax.trans hspec.2.2⟩

/-- Refusal control 1: `op = 2#64 ≠ 1#64` returns `-44`. -/
theorem witness_refusal_bad_op :
    let regs := litFindWitnessRegs 2#64 witnessSwarHay.size
    let a := call regs litFindWitnessStk witnessSwarCtx witnessSwarHay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    valid layout a = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      u.r .rax = BitVec.ofInt 64 (-44) := by
  have hv : valid layout (call (litFindWitnessRegs 2#64 witnessSwarHay.size) litFindWitnessStk
      witnessSwarCtx witnessSwarHay) = true :=
    litFindWitness_valid (by decide) (by decide)
  have hspec : litFindAbiSpec witnessSwarCtx.toList witnessSwarHay.toList 2#64 =
      BitVec.ofInt 64 (-44) := by decide
  obtain ⟨_, _, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    lit_find_first_match_native_run hv (by decide) (by decide)
  exact ⟨hv, u, insns, hexec, hinsns, hrax.trans hspec⟩

/-- Refusal control 2: empty needle (`nlen = 0`) returns `-1`. -/
def witnessZeroNeedleCtx : Array UInt8 := litFindWitnessCtx 0 []

theorem witness_refusal_empty_needle :
    let regs := litFindWitnessRegs 1#64 witnessTailHay.size
    let a := call regs litFindWitnessStk witnessZeroNeedleCtx witnessTailHay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    valid layout a = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      u.r .rax = BitVec.ofInt 64 (-1) := by
  have hv : valid layout (call (litFindWitnessRegs 1#64 witnessTailHay.size) litFindWitnessStk
      witnessZeroNeedleCtx witnessTailHay) = true :=
    litFindWitness_valid (by decide) (by decide)
  have hspec : litFindAbiSpec witnessZeroNeedleCtx.toList witnessTailHay.toList 1#64 =
      BitVec.ofInt 64 (-1) := by decide
  obtain ⟨_, _, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    lit_find_first_match_native_run hv (by decide) (by decide)
  exact ⟨hv, u, insns, hexec, hinsns, hrax.trans hspec⟩

/-- Refusal control 3: oversized needle (`nlen = 65 > 64`) returns `-1`. -/
def witnessOverNeedleCtx : Array UInt8 := litFindWitnessCtx 65 [97]

theorem witness_refusal_oversized_needle :
    let regs := litFindWitnessRegs 1#64 witnessTailHay.size
    let a := call regs litFindWitnessStk witnessOverNeedleCtx witnessTailHay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    valid layout a = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      u.r .rax = BitVec.ofInt 64 (-1) := by
  have hv : valid layout (call (litFindWitnessRegs 1#64 witnessTailHay.size) litFindWitnessStk
      witnessOverNeedleCtx witnessTailHay) = true :=
    litFindWitness_valid (by decide) (by decide)
  have hspec : litFindAbiSpec witnessOverNeedleCtx.toList witnessTailHay.toList 1#64 =
      BitVec.ofInt 64 (-1) := by decide
  obtain ⟨_, _, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    lit_find_first_match_native_run hv (by decide) (by decide)
  exact ⟨hv, u, insns, hexec, hinsns, hrax.trans hspec⟩

/-- Refusal control 4: oversized haystack (`len = 65537 > 65536`) returns `-1`. -/
theorem witness_refusal_oversized_haystack :
    let hay := Array.replicate 65537 (97 : UInt8)
    let regs := litFindWitnessRegs 1#64 hay.size
    let a := call regs litFindWitnessStk witnessTailCtx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    valid layout a = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      u.r .rax = BitVec.ofInt 64 (-1) := by
  intro hay regs a S
  have hsz : hay.size = 65537 := Array.size_replicate
  have hv : valid layout a = true :=
    litFindWitness_valid (by decide) (by omega)
  have hrcx : (regs .rcx).toNat = hay.size := by
    simp only [regs, litFindWitnessRegs, w_toNat _ (by omega : hay.size < 2^64)]
  have hspec : litFindAbiSpec witnessTailCtx.toList hay.toList 1#64 = BitVec.ofInt 64 (-1) := by
    unfold litFindAbiSpec
    have hgt : hay.size > 65536 := by omega
    simp [hgt]
  obtain ⟨_, _, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    lit_find_first_match_native_run hv (by decide) hrcx
  exact ⟨hv, u, insns, hexec, hinsns, hrax.trans hspec⟩

end NobleSearch.LiteralFind.FirstMatch
