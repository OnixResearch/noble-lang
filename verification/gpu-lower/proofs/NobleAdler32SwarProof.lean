import NobleAdler32Avx512ByteProof

/-!
# NobleAdler32SwarProof — Universal Algorithmic, Lane-Overflow & RFC 1950 Soundness for `adler32_swar.nssa`

Formally verifies the exact 32-byte SWAR horizontal multiply-shift algorithm implemented in
`kernels/crypto/adler32_swar.nssa`:

1. **Exact 32-Byte SWAR Zero-Lane-Carry & Bit-Level Multiply-Shift Soundness (`swar_hdot4_u64_exact`,
   `swar_even_odd_wsum_u64_exact`):**
   - Proves that across all 4 × 8-byte words `(w0, w1, w2, w3)`, every 16-bit lane of
     `even_tot`, `odd_tot`, `eo_tot`, and `eo_w = 3*(e0+o0) + 2*(e1+o1) + 1*(e2+o2)` stays
     strictly `< 2^16`, AND the 64-bit SWAR horizontal multiply-shifts:
     - `(eo_tot * 0x0001000100010001) >>> 48 = byteSum bs`
     - `(eo_w   * 0x0001000100010001) >>> 48 = 3*byteSum(w0) + 2*byteSum(w1) + byteSum(w2)`
     - `(even_tot * 0x0008000600040002 + odd_tot * 0x0007000500030001) >>> 48 = intra-word weighted sum`
     produce zero inter-lane overflow and ZERO 64-bit wraparound!
2. **Universal 32-Byte SWAR Step Refinement (`swarBlock32_refines_adler32Raw`):**
   - Proves for ALL `s1, s2 : Nat` and ALL arbitrary 32-byte blocks `bs` (`bs.length = 32`) that
     `(s1 + bsum, s2 + 32 * s1 + 8 * inter + wsum) = adler32Raw s1 s2 bs`.
3. **Universal 4096-Byte Chunk No-32-Bit-Overflow & All-Length RFC 1950 Soundness:**
   - `swar_chunk4096_no_u32_overflow`: for ANY `≤ 4096`-byte chunk (`128 × 32 ≤ 5552`),
     `s1' < 2^21` and `s2' < 2^32` (discharging deferred modulo-65521 wrap safety).
   - `adler32SwarAlgo_eq_adler32Mod`: for ALL arbitrary byte lists `bs` of ANY length and ALL
     initial `s1 < 65521, s2 < 65521`, the 4096-byte chunked SWAR + `mod65521Fold2` algorithm
     equals RFC 1950 `adler32Mod s1 s2 bs` identically!
   - `adler32SwarAbi_rejects_oversized`: `len > 1073741824 → -1` fail-closed refusal.
   - Kernel-checked RFC 1950 KATs (`"" → 0x00000001`, `"Wikipedia" → 0x11E60398`,
     streaming `"Wiki" ++ "pedia" → 0x11E60398`).

Honest Scope Note:
This module proves the exact 32-byte SWAR algorithm, 64-bit lane-arithmetic carry freedom,
4096-byte chunk no-overflow, and all-length RFC 1950 soundness of `kernels/crypto/adler32_swar.nssa`.
End-to-end exact x86-64 machine-byte refinement (`987 B` AVX-512 VNNI) is proved separately in
`NobleAdler32Avx512ByteProof.lean`.

Pure Lean 4.35 (`0 sorry`, `0 admit`, `0 axiom`, `0 partial`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`).
-/

set_option autoImplicit false

namespace NobleAdler32SwarProof

open NobleAdler32Avx512ByteProof (
  ADLER_MOD adler32Raw adler32Mod adler32Mod_eq_raw_mod adler32InitUnpack
  adler32Spec adler32AbiSpec
  byteSum weightedSum adler32Raw_closed_form adler32Raw_append
  nmax_5552_no_u32_overflow mod65521Fold2 mod65521Fold2_eq_mod)

/-! ============================================================================
    SECTION 1: Exact 64-Bit 4×16-Bit Lane Packing & SWAR Multiply-Shift Algebra
    ============================================================================ -/

/-- Pack four 16-bit unsigned lane values `(l0, l1, l2, l3)` into a 64-bit natural word:
    `l0 + 2^16 * l1 + 2^32 * l2 + 2^48 * l3`. -/
def packLanes4 (l0 l1 l2 l3 : Nat) : Nat :=
  l0 + 65536 * l1 + 4294967296 * l2 + 281474976710656 * l3

/-- `0x0001000100010001` (`%m_ones` in `kernels/crypto/adler32_swar.nssa`). -/
def swarMOnes : Nat := 0x0001000100010001

/-- `0x0008000600040002` (`%m_even` in `kernels/crypto/adler32_swar.nssa`). -/
def swarMEven : Nat := 0x0008000600040002

/-- `0x0007000500030001` (`%m_odd` in `kernels/crypto/adler32_swar.nssa`). -/
def swarMOdd : Nat := 0x0007000500030001

private theorem mul_mod_div_lane3 (c0 c1 c2 c3 hi : Nat)
    (h0 : c0 < 65536) (h1 : c1 < 65536) (h2 : c2 < 65536) (h3 : c3 < 65536) :
    ((c0 + 65536 * c1 + 4294967296 * c2 + 281474976710656 * c3 + 18446744073709551616 * hi) %
      18446744073709551616) / 281474976710656 = c3 := by
  rw [Nat.add_mul_mod_self_left]
  have hlow : c0 + 65536 * c1 + 4294967296 * c2 < 281474976710656 := by omega
  have hlt64 : c0 + 65536 * c1 + 4294967296 * c2 + 281474976710656 * c3 < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt hlt64, Nat.add_mul_div_left _ _ (by decide : 0 < 281474976710656),
      Nat.div_eq_of_lt hlow, Nat.zero_add]

private theorem packLanes4_mul_const (a0 a1 a2 a3 k : Nat) :
    packLanes4 a0 a1 a2 a3 * k =
      k * a0 + (65536 * k) * a1 + (4294967296 * k) * a2 + (281474976710656 * k) * a3 := by
  unfold packLanes4
  simp only [Nat.add_mul]
  rw [Nat.mul_comm a0 k, Nat.mul_right_comm 65536 a1 k,
      Nat.mul_right_comm 4294967296 a2 k, Nat.mul_right_comm 281474976710656 a3 k]

/-- Universal exactness of the 64-bit SWAR horizontal sum trick (`* 0x0001000100010001 >>> 48`):
    whenever the running lane sums stay strictly below `2^16`,
    `(packLanes4 a0 a1 a2 a3 * swarMOnes) % 2^64 / 2^48 = a0 + a1 + a2 + a3`
    with ZERO inter-lane carry bleed! -/
theorem swar_hsum4_u64_exact (a0 a1 a2 a3 : Nat)
    (hsum : a0 + a1 + a2 + a3 < 65536) :
    ((packLanes4 a0 a1 a2 a3 * swarMOnes) % 18446744073709551616) / 281474976710656 =
      a0 + a1 + a2 + a3 := by
  rw [packLanes4_mul_const]
  have hk0 : swarMOnes = 1 + 65536 + 4294967296 + 281474976710656 := rfl
  have hk1 : 65536 * swarMOnes = 65536 + 4294967296 + 281474976710656 + 18446744073709551616 := rfl
  have hk2 : 4294967296 * swarMOnes = 4294967296 + 281474976710656 + 18446744073709551616 * 1 + 18446744073709551616 * 65536 := rfl
  have hk3 : 281474976710656 * swarMOnes = 281474976710656 + 18446744073709551616 * 1 + 18446744073709551616 * 65536 + 18446744073709551616 * 4294967296 := rfl
  rw [hk3, hk2, hk1, hk0]
  have hexpand :
      (1 + 65536 + 4294967296 + 281474976710656) * a0 +
      (65536 + 4294967296 + 281474976710656 + 18446744073709551616) * a1 +
      (4294967296 + 281474976710656 + 18446744073709551616 * 1 + 18446744073709551616 * 65536) * a2 +
      (281474976710656 + 18446744073709551616 * 1 + 18446744073709551616 * 65536 + 18446744073709551616 * 4294967296) * a3 =
      (a0 + 65536 * (a0 + a1) + 4294967296 * (a0 + a1 + a2) +
        281474976710656 * (a0 + a1 + a2 + a3) +
        18446744073709551616 * (a1 + a2 + 65536 * a2 + a3 + 65536 * a3 + 4294967296 * a3)) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    ac_rfl
  rw [hexpand]
  exact mul_mod_div_lane3 _ _ _ _ _ (by omega) (by omega) (by omega) hsum

/-- Exactness of the combined even+odd weighted SWAR multiply-add-shift in `adler32_swar.nssa`:
    `((even_tot * %m_even + odd_tot * %m_odd) % 2^64) >>> 48` equals
    `(8*e0 + 7*o0) + (6*e1 + 5*o1) + (4*e2 + 3*o2) + (2*e3 + 1*o3)` with ZERO carry bleed! -/
theorem swar_even_odd_wsum_u64_exact (e0 e1 e2 e3 o0 o1 o2 o3 : Nat)
    (he0 : e0 ≤ 1020) (he1 : e1 ≤ 1020) (he2 : e2 ≤ 1020) (he3 : e3 ≤ 1020)
    (ho0 : o0 ≤ 1020) (ho1 : o1 ≤ 1020) (ho2 : o2 ≤ 1020) (ho3 : o3 ≤ 1020) :
    ((packLanes4 e0 e1 e2 e3 * swarMEven + packLanes4 o0 o1 o2 o3 * swarMOdd) %
      18446744073709551616) / 281474976710656 =
      8 * e0 + 7 * o0 + 6 * e1 + 5 * o1 + 4 * e2 + 3 * o2 + 2 * e3 + o3 := by
  rw [packLanes4_mul_const, packLanes4_mul_const]
  have hek0 : swarMEven = 2 + 65536 * 4 + 4294967296 * 6 + 281474976710656 * 8 := rfl
  have hek1 : 65536 * swarMEven = 65536 * 2 + 4294967296 * 4 + 281474976710656 * 6 + 18446744073709551616 * 8 := rfl
  have hek2 : 4294967296 * swarMEven = 4294967296 * 2 + 281474976710656 * 4 + 18446744073709551616 * 6 + 18446744073709551616 * (65536 * 8) := rfl
  have hek3 : 281474976710656 * swarMEven = 281474976710656 * 2 + 18446744073709551616 * 4 + 18446744073709551616 * (65536 * 6) + 18446744073709551616 * (4294967296 * 8) := rfl
  have hok0 : swarMOdd = 1 + 65536 * 3 + 4294967296 * 5 + 281474976710656 * 7 := rfl
  have hok1 : 65536 * swarMOdd = 65536 * 1 + 4294967296 * 3 + 281474976710656 * 5 + 18446744073709551616 * 7 := rfl
  have hok2 : 4294967296 * swarMOdd = 4294967296 * 1 + 281474976710656 * 3 + 18446744073709551616 * 5 + 18446744073709551616 * (65536 * 7) := rfl
  have hok3 : 281474976710656 * swarMOdd = 281474976710656 * 1 + 18446744073709551616 * 3 + 18446744073709551616 * (65536 * 5) + 18446744073709551616 * (4294967296 * 7) := rfl
  rw [hek3, hek2, hek1, hek0, hok3, hok2, hok1, hok0]
  have hexpand :
      ((2 + 65536 * 4 + 4294967296 * 6 + 281474976710656 * 8) * e0 +
       (65536 * 2 + 4294967296 * 4 + 281474976710656 * 6 + 18446744073709551616 * 8) * e1 +
       (4294967296 * 2 + 281474976710656 * 4 + 18446744073709551616 * 6 + 18446744073709551616 * (65536 * 8)) * e2 +
       (281474976710656 * 2 + 18446744073709551616 * 4 + 18446744073709551616 * (65536 * 6) + 18446744073709551616 * (4294967296 * 8)) * e3) +
      ((1 + 65536 * 3 + 4294967296 * 5 + 281474976710656 * 7) * o0 +
       (65536 * 1 + 4294967296 * 3 + 281474976710656 * 5 + 18446744073709551616 * 7) * o1 +
       (4294967296 * 1 + 281474976710656 * 3 + 18446744073709551616 * 5 + 18446744073709551616 * (65536 * 7)) * o2 +
       (281474976710656 * 1 + 18446744073709551616 * 3 + 18446744073709551616 * (65536 * 5) + 18446744073709551616 * (4294967296 * 7)) * o3) =
      ((2 * e0 + o0) +
       65536 * (4 * e0 + 2 * e1 + 3 * o0 + o1) +
       4294967296 * (6 * e0 + 4 * e1 + 2 * e2 + 5 * o0 + 3 * o1 + o2) +
       281474976710656 * (8 * e0 + 7 * o0 + 6 * e1 + 5 * o1 + 4 * e2 + 3 * o2 + 2 * e3 + o3) +
       18446744073709551616 * (8 * e1 + 6 * e2 + 65536 * (8 * e2) + 4 * e3 + 65536 * (6 * e3) + 4294967296 * (8 * e3) +
                 7 * o1 + 5 * o2 + 65536 * (7 * o2) + 3 * o3 + 65536 * (5 * o3) + 4294967296 * (7 * o3))) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    ac_rfl
  rw [hexpand]
  exact mul_mod_div_lane3 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-! ============================================================================
    SECTION 2: Exact 32-Byte SWAR Inner Loop Step & Universal Refinement
    ============================================================================ -/

/-- Byte at index `i` of `bs` as a `Nat` (`0` if out of range). -/
def byteAt (bs : List UInt8) (i : Nat) : Nat :=
  (bs.getD i 0).toNat

/-- Even-byte lane `l ∈ {0,1,2,3}` of 8-byte word `w ∈ {0,1,2,3}` (`bs[8*w + 2*l]`). -/
def swarEvenLane (bs : List UInt8) (w l : Nat) : Nat :=
  byteAt bs (8 * w + 2 * l)

/-- Odd-byte lane `l ∈ {0,1,2,3}` of 8-byte word `w ∈ {0,1,2,3}` (`bs[8*w + 2*l + 1]`). -/
def swarOddLane (bs : List UInt8) (w l : Nat) : Nat :=
  byteAt bs (8 * w + 2 * l + 1)

/-- Exact 64-bit `even_tot` register across the 4 words of a 32-byte SWAR block. -/
def swarEvenTotWord (bs : List UInt8) : Nat :=
  packLanes4
    (swarEvenLane bs 0 0 + swarEvenLane bs 1 0 + swarEvenLane bs 2 0 + swarEvenLane bs 3 0)
    (swarEvenLane bs 0 1 + swarEvenLane bs 1 1 + swarEvenLane bs 2 1 + swarEvenLane bs 3 1)
    (swarEvenLane bs 0 2 + swarEvenLane bs 1 2 + swarEvenLane bs 2 2 + swarEvenLane bs 3 2)
    (swarEvenLane bs 0 3 + swarEvenLane bs 1 3 + swarEvenLane bs 2 3 + swarEvenLane bs 3 3)

/-- Exact 64-bit `odd_tot` register across the 4 words of a 32-byte SWAR block. -/
def swarOddTotWord (bs : List UInt8) : Nat :=
  packLanes4
    (swarOddLane bs 0 0 + swarOddLane bs 1 0 + swarOddLane bs 2 0 + swarOddLane bs 3 0)
    (swarOddLane bs 0 1 + swarOddLane bs 1 1 + swarOddLane bs 2 1 + swarOddLane bs 3 1)
    (swarOddLane bs 0 2 + swarOddLane bs 1 2 + swarOddLane bs 2 2 + swarOddLane bs 3 2)
    (swarOddLane bs 0 3 + swarOddLane bs 1 3 + swarOddLane bs 2 3 + swarOddLane bs 3 3)

/-- Exact 64-bit `eo_w = 3*(e0+o0) + 2*(e1+o1) + 1*(e2+o2)` register in `adler32_swar.nssa`. -/
def swarEoWWord (bs : List UInt8) : Nat :=
  let lane := fun l =>
    3 * (swarEvenLane bs 0 l + swarOddLane bs 0 l) +
    2 * (swarEvenLane bs 1 l + swarOddLane bs 1 l) +
    (swarEvenLane bs 2 l + swarOddLane bs 2 l)
  packLanes4 (lane 0) (lane 1) (lane 2) (lane 3)

/-- Exact 32-byte SWAR step computed via the 64-bit multiply-shift formulas of
    `kernels/crypto/adler32_swar.nssa` (lines 108-123). -/
def swarBlock32Step (s1 s2 : Nat) (bs : List UInt8) : Nat × Nat :=
  let evenTot := swarEvenTotWord bs
  let oddTot  := swarOddTotWord bs
  let eoTot   := evenTot + oddTot
  let bsum    := ((eoTot * swarMOnes) % 18446744073709551616) / 281474976710656
  let inter   := ((swarEoWWord bs * swarMOnes) % 18446744073709551616) / 281474976710656
  let wsum    := ((evenTot * swarMEven + oddTot * swarMOdd) % 18446744073709551616) / 281474976710656
  (s1 + bsum, s2 + 32 * s1 + 8 * inter + wsum)

private theorem byteAt_le_255 (bs : List UInt8) (i : Nat) : byteAt bs i ≤ 255 := by
  unfold byteAt
  exact Nat.le_of_lt_succ (bs.getD i 0).toNat_lt

private def swarSumSlice (bs : List UInt8) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => byteAt bs base + swarSumSlice bs (base + 1) k

private def swarWsumSlice32 (bs : List UInt8) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (32 - base) * byteAt bs base + swarWsumSlice32 bs (base + 1) k

private theorem swarSumSlice_eq_byteSum_drop (bs : List UInt8) (base k : Nat)
    (hlen : bs.length = 32) (hsum : base + k = 32) :
    swarSumSlice bs base k = byteSum (bs.drop base) := by
  induction k generalizing base with
  | zero =>
      have hbase : base = 32 := by omega
      subst hbase
      rw [swarSumSlice, List.drop_of_length_le (by omega), byteSum]
  | succ k ih =>
      have hlt : base < bs.length := by omega
      have hdrop : bs.drop base = bs[base] :: bs.drop (base + 1) := List.drop_eq_getElem_cons hlt
      have hget : byteAt bs base = bs[base].toNat := by simp [byteAt, List.getD, hlt]
      rw [swarSumSlice, hdrop, byteSum, hget, ih (base + 1) (by omega)]

private theorem swarWsumSlice32_eq_weightedSum_drop (bs : List UInt8) (base k : Nat)
    (hlen : bs.length = 32) (hsum : base + k = 32) :
    swarWsumSlice32 bs base k = weightedSum (bs.drop base) := by
  induction k generalizing base with
  | zero =>
      have hbase : base = 32 := by omega
      subst hbase
      rw [swarWsumSlice32, List.drop_of_length_le (by omega), weightedSum]
  | succ k ih =>
      have hlt : base < bs.length := by omega
      have hdrop : bs.drop base = bs[base] :: bs.drop (base + 1) := List.drop_eq_getElem_cons hlt
      have hget : byteAt bs base = bs[base].toNat := by simp [byteAt, List.getD, hlt]
      have hdlen : (bs.drop (base + 1)).length + 1 = 32 - base := by
        simp [List.length_drop, hlen]; omega
      rw [swarWsumSlice32, hdrop, weightedSum, hget, hdlen, ih (base + 1) (by omega)]

private theorem byteSum_eq_swarSumSlice32 (bs : List UInt8) (hlen : bs.length = 32) :
    byteSum bs = swarSumSlice bs 0 32 := by
  have h := swarSumSlice_eq_byteSum_drop bs 0 32 hlen (by omega)
  rw [List.drop_zero] at h
  exact h.symm

private theorem weightedSum_eq_swarWsumSlice32 (bs : List UInt8) (hlen : bs.length = 32) :
    weightedSum bs = swarWsumSlice32 bs 0 32 := by
  have h := swarWsumSlice32_eq_weightedSum_drop bs 0 32 hlen (by omega)
  rw [List.drop_zero] at h
  exact h.symm

private theorem swarSumSlice_add (bs : List UInt8) (base m n : Nat) :
    swarSumSlice bs base (m + n) = swarSumSlice bs base m + swarSumSlice bs (base + m) n := by
  induction m generalizing base with
  | zero => simp [swarSumSlice]
  | succ m ih =>
      simp only [Nat.succ_add, swarSumSlice]
      rw [ih (base + 1), show base + 1 + m = base + (m + 1) by omega]
      omega

private theorem swarWsumSlice32_add (bs : List UInt8) (base m n : Nat) :
    swarWsumSlice32 bs base (m + n) = swarWsumSlice32 bs base m + swarWsumSlice32 bs (base + m) n := by
  induction m generalizing base with
  | zero => simp [swarWsumSlice32]
  | succ m ih =>
      simp only [Nat.succ_add, swarWsumSlice32]
      rw [ih (base + 1), show base + 1 + m = base + (m + 1) by omega]
      omega

private theorem swarSumSlice_word8 (bs : List UInt8) (base : Nat) :
    swarSumSlice bs base 8 =
      byteAt bs base + byteAt bs (base + 1) + byteAt bs (base + 2) + byteAt bs (base + 3) +
      byteAt bs (base + 4) + byteAt bs (base + 5) + byteAt bs (base + 6) + byteAt bs (base + 7) := by
  simp only [swarSumSlice]
  rw [show base + 1 + 1 = base + 2 by omega,
      show base + 2 + 1 = base + 3 by omega,
      show base + 3 + 1 = base + 4 by omega,
      show base + 4 + 1 = base + 5 by omega,
      show base + 5 + 1 = base + 6 by omega,
      show base + 6 + 1 = base + 7 by omega]
  omega

private theorem swarWsumSlice32_word8 (bs : List UInt8) (w : Nat) (hw : w ≤ 3) :
    swarWsumSlice32 bs (8 * w) 8 =
      8 * (3 - w) * (byteAt bs (8 * w) + byteAt bs (8 * w + 1) + byteAt bs (8 * w + 2) +
                     byteAt bs (8 * w + 3) + byteAt bs (8 * w + 4) + byteAt bs (8 * w + 5) +
                     byteAt bs (8 * w + 6) + byteAt bs (8 * w + 7)) +
      (8 * byteAt bs (8 * w) + 7 * byteAt bs (8 * w + 1) + 6 * byteAt bs (8 * w + 2) +
       5 * byteAt bs (8 * w + 3) + 4 * byteAt bs (8 * w + 4) + 3 * byteAt bs (8 * w + 5) +
       2 * byteAt bs (8 * w + 6) + byteAt bs (8 * w + 7)) := by
  have h : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    (simp only [swarWsumSlice32, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]; omega)

private theorem sum4_interleave (a0 b0 c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Nat) :
    (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) + (c0 + c1 + c2 + c3) + (d0 + d1 + d2 + d3) =
    (a0 + b0 + c0 + d0) + (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) + (a3 + b3 + c3 + d3) := by
  omega

private theorem pair8_sum (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 =
    (x0 + x1) + (x2 + x3) + (x4 + x5) + (x6 + x7) := by
  omega

private theorem pair8_wsum (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    8 * x0 + 7 * x1 + 6 * x2 + 5 * x3 + 4 * x4 + 3 * x5 + 2 * x6 + x7 =
    (8 * x0 + 7 * x1) + (6 * x2 + 5 * x3) + (4 * x4 + 3 * x5) + (2 * x6 + x7) := by
  omega

private theorem swarSumSlice_split32 (bs : List UInt8) :
    swarSumSlice bs 0 32 =
      swarSumSlice bs 0 8 + swarSumSlice bs 8 8 + swarSumSlice bs 16 8 + swarSumSlice bs 24 8 := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by rfl,
      swarSumSlice_add, swarSumSlice_add, swarSumSlice_add]
  simp only [Nat.reduceAdd]
  omega

private theorem swarWsumSlice32_split32 (bs : List UInt8) :
    swarWsumSlice32 bs 0 32 =
      swarWsumSlice32 bs 0 8 + swarWsumSlice32 bs 8 8 + swarWsumSlice32 bs 16 8 + swarWsumSlice32 bs 24 8 := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by rfl,
      swarWsumSlice32_add, swarWsumSlice32_add, swarWsumSlice32_add]
  simp only [Nat.reduceAdd]
  omega

private theorem sum4_pair_shuffle (a b c d e f g h : Nat) :
    a + b + c + d + (e + f + g + h) = (a + e) + (b + f) + (c + g) + (d + h) := by omega

private theorem inter321_shuffle (p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3 : Nat) :
    (3 * p0 + 2 * q0 + r0) + (3 * p1 + 2 * q1 + r1) + (3 * p2 + 2 * q2 + r2) + (3 * p3 + 2 * q3 + r3) =
    3 * (p0 + p1 + p2 + p3) + 2 * (q0 + q1 + q2 + q3) + (r0 + r1 + r2 + r3) := by omega

private theorem wpair_shuffle (c1 c2 a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    c1 * (a0 + a1 + a2 + a3) + c2 * (b0 + b1 + b2 + b3) =
    (c1 * a0 + c2 * b0) + (c1 * a1 + c2 * b1) + (c1 * a2 + c2 * b2) + (c1 * a3 + c2 * b3) := by
  simp only [Nat.mul_add]; omega

private theorem group8_pairs (p0 p1 p2 p3 q0 q1 q2 q3 : Nat) :
    p0 + p1 + p2 + p3 + q0 + q1 + q2 + q3 = (p0 + p1) + (p2 + p3) + (q0 + q1) + (q2 + q3) := by omega

private theorem combine_words4 (s2 s1 w0 w1 w2 w3 i0 i1 i2 i3 : Nat) :
    s2 + 32 * s1 + 8 * (3 * w0 + 2 * w1 + w2) + (i0 + i1 + i2 + i3) =
    s2 + 32 * s1 + ((8 * (3 - 0) * w0 + i0) + (8 * (3 - 1) * w1 + i1) +
                    (8 * (3 - 2) * w2 + i2) + (8 * (3 - 3) * w3 + i3)) := by omega

private theorem packLanes4_add (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    packLanes4 a0 a1 a2 a3 + packLanes4 b0 b1 b2 b3 =
    packLanes4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  unfold packLanes4; omega

/-- **Universal 32-Byte SWAR Step Refinement (`swarBlock32_refines_adler32Raw`)**:
    For ALL `s1, s2 : Nat` and ALL arbitrary 32-byte blocks `bs`, one 32-byte SWAR iteration
    in `kernels/crypto/adler32_swar.nssa` produces the EXACT byte-wise `adler32Raw s1 s2 bs`! -/
theorem swarBlock32_refines_adler32Raw (s1 s2 : Nat) (bs : List UInt8) (hlen : bs.length = 32) :
    swarBlock32Step s1 s2 bs = adler32Raw s1 s2 bs := by
  rw [adler32Raw_closed_form, hlen, byteSum_eq_swarSumSlice32 bs hlen,
      weightedSum_eq_swarWsumSlice32 bs hlen]
  unfold swarBlock32Step swarEvenTotWord swarOddTotWord swarEoWWord swarEvenLane swarOddLane
  dsimp only
  have hle : ∀ i, byteAt bs i ≤ 255 := byteAt_le_255 bs
  rw [packLanes4_add]
  have hBsum := swar_hsum4_u64_exact
    (byteAt bs 0 + byteAt bs 8 + byteAt bs 16 + byteAt bs 24 +
      (byteAt bs 1 + byteAt bs 9 + byteAt bs 17 + byteAt bs 25))
    (byteAt bs 2 + byteAt bs 10 + byteAt bs 18 + byteAt bs 26 +
      (byteAt bs 3 + byteAt bs 11 + byteAt bs 19 + byteAt bs 27))
    (byteAt bs 4 + byteAt bs 12 + byteAt bs 20 + byteAt bs 28 +
      (byteAt bs 5 + byteAt bs 13 + byteAt bs 21 + byteAt bs 29))
    (byteAt bs 6 + byteAt bs 14 + byteAt bs 22 + byteAt bs 30 +
      (byteAt bs 7 + byteAt bs 15 + byteAt bs 23 + byteAt bs 31))
    (by
      have s0 : byteAt bs 0 + byteAt bs 8 + byteAt bs 16 + byteAt bs 24 +
          (byteAt bs 1 + byteAt bs 9 + byteAt bs 17 + byteAt bs 25) ≤ 2040 := by
        have := hle 0; have := hle 1; have := hle 8; have := hle 9
        have := hle 16; have := hle 17; have := hle 24; have := hle 25; omega
      have s1' : byteAt bs 2 + byteAt bs 10 + byteAt bs 18 + byteAt bs 26 +
          (byteAt bs 3 + byteAt bs 11 + byteAt bs 19 + byteAt bs 27) ≤ 2040 := by
        have := hle 2; have := hle 3; have := hle 10; have := hle 11
        have := hle 18; have := hle 19; have := hle 26; have := hle 27; omega
      have s2' : byteAt bs 4 + byteAt bs 12 + byteAt bs 20 + byteAt bs 28 +
          (byteAt bs 5 + byteAt bs 13 + byteAt bs 21 + byteAt bs 29) ≤ 2040 := by
        have := hle 4; have := hle 5; have := hle 12; have := hle 13
        have := hle 20; have := hle 21; have := hle 28; have := hle 29; omega
      have s3' : byteAt bs 6 + byteAt bs 14 + byteAt bs 22 + byteAt bs 30 +
          (byteAt bs 7 + byteAt bs 15 + byteAt bs 23 + byteAt bs 31) ≤ 2040 := by
        have := hle 6; have := hle 7; have := hle 14; have := hle 15
        have := hle 22; have := hle 23; have := hle 30; have := hle 31; omega
      omega)
  have hInter := swar_hsum4_u64_exact
    (3 * (byteAt bs 0 + byteAt bs 1) + 2 * (byteAt bs 8 + byteAt bs 9) + (byteAt bs 16 + byteAt bs 17))
    (3 * (byteAt bs 2 + byteAt bs 3) + 2 * (byteAt bs 10 + byteAt bs 11) + (byteAt bs 18 + byteAt bs 19))
    (3 * (byteAt bs 4 + byteAt bs 5) + 2 * (byteAt bs 12 + byteAt bs 13) + (byteAt bs 20 + byteAt bs 21))
    (3 * (byteAt bs 6 + byteAt bs 7) + 2 * (byteAt bs 14 + byteAt bs 15) + (byteAt bs 22 + byteAt bs 23))
    (by
      have i0 : 3 * (byteAt bs 0 + byteAt bs 1) + 2 * (byteAt bs 8 + byteAt bs 9) + (byteAt bs 16 + byteAt bs 17) ≤ 3060 := by
        have := hle 0; have := hle 1; have := hle 8; have := hle 9; have := hle 16; have := hle 17; omega
      have i1 : 3 * (byteAt bs 2 + byteAt bs 3) + 2 * (byteAt bs 10 + byteAt bs 11) + (byteAt bs 18 + byteAt bs 19) ≤ 3060 := by
        have := hle 2; have := hle 3; have := hle 10; have := hle 11; have := hle 18; have := hle 19; omega
      have i2 : 3 * (byteAt bs 4 + byteAt bs 5) + 2 * (byteAt bs 12 + byteAt bs 13) + (byteAt bs 20 + byteAt bs 21) ≤ 3060 := by
        have := hle 4; have := hle 5; have := hle 12; have := hle 13; have := hle 20; have := hle 21; omega
      have i3 : 3 * (byteAt bs 6 + byteAt bs 7) + 2 * (byteAt bs 14 + byteAt bs 15) + (byteAt bs 22 + byteAt bs 23) ≤ 3060 := by
        have := hle 6; have := hle 7; have := hle 14; have := hle 15; have := hle 22; have := hle 23; omega
      omega)
  have hWsum := swar_even_odd_wsum_u64_exact
    (byteAt bs 0 + byteAt bs 8 + byteAt bs 16 + byteAt bs 24)
    (byteAt bs 2 + byteAt bs 10 + byteAt bs 18 + byteAt bs 26)
    (byteAt bs 4 + byteAt bs 12 + byteAt bs 20 + byteAt bs 28)
    (byteAt bs 6 + byteAt bs 14 + byteAt bs 22 + byteAt bs 30)
    (byteAt bs 1 + byteAt bs 9 + byteAt bs 17 + byteAt bs 25)
    (byteAt bs 3 + byteAt bs 11 + byteAt bs 19 + byteAt bs 27)
    (byteAt bs 5 + byteAt bs 13 + byteAt bs 21 + byteAt bs 29)
    (byteAt bs 7 + byteAt bs 15 + byteAt bs 23 + byteAt bs 31)
    (by have := hle 0; have := hle 8; have := hle 16; have := hle 24; omega)
    (by have := hle 2; have := hle 10; have := hle 18; have := hle 26; omega)
    (by have := hle 4; have := hle 12; have := hle 20; have := hle 28; omega)
    (by have := hle 6; have := hle 14; have := hle 22; have := hle 30; omega)
    (by have := hle 1; have := hle 9; have := hle 17; have := hle 25; omega)
    (by have := hle 3; have := hle 11; have := hle 19; have := hle 27; omega)
    (by have := hle 5; have := hle 13; have := hle 21; have := hle 29; omega)
    (by have := hle 7; have := hle 15; have := hle 23; have := hle 31; omega)
  simp only [Nat.reduceAdd, Nat.reduceMul]
  rw [hBsum, hInter, hWsum,
      swarSumSlice_split32 bs, swarWsumSlice32_split32 bs,
      swarSumSlice_word8 bs 0, swarSumSlice_word8 bs 8, swarSumSlice_word8 bs 16, swarSumSlice_word8 bs 24,
      swarWsumSlice32_word8 bs 0 (by decide), swarWsumSlice32_word8 bs 1 (by decide),
      swarWsumSlice32_word8 bs 2 (by decide), swarWsumSlice32_word8 bs 3 (by decide)]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  apply Prod.ext
  · dsimp only
    apply congrArg (s1 + ·)
    rw [sum4_pair_shuffle (byteAt bs 0) (byteAt bs 8) (byteAt bs 16) (byteAt bs 24)
                          (byteAt bs 1) (byteAt bs 9) (byteAt bs 17) (byteAt bs 25),
        sum4_pair_shuffle (byteAt bs 2) (byteAt bs 10) (byteAt bs 18) (byteAt bs 26)
                          (byteAt bs 3) (byteAt bs 11) (byteAt bs 19) (byteAt bs 27),
        sum4_pair_shuffle (byteAt bs 4) (byteAt bs 12) (byteAt bs 20) (byteAt bs 28)
                          (byteAt bs 5) (byteAt bs 13) (byteAt bs 21) (byteAt bs 29),
        sum4_pair_shuffle (byteAt bs 6) (byteAt bs 14) (byteAt bs 22) (byteAt bs 30)
                          (byteAt bs 7) (byteAt bs 15) (byteAt bs 23) (byteAt bs 31),
        pair8_sum (byteAt bs 0) (byteAt bs 1) (byteAt bs 2) (byteAt bs 3)
                  (byteAt bs 4) (byteAt bs 5) (byteAt bs 6) (byteAt bs 7),
        pair8_sum (byteAt bs 8) (byteAt bs 9) (byteAt bs 10) (byteAt bs 11)
                  (byteAt bs 12) (byteAt bs 13) (byteAt bs 14) (byteAt bs 15),
        pair8_sum (byteAt bs 16) (byteAt bs 17) (byteAt bs 18) (byteAt bs 19)
                  (byteAt bs 20) (byteAt bs 21) (byteAt bs 22) (byteAt bs 23),
        pair8_sum (byteAt bs 24) (byteAt bs 25) (byteAt bs 26) (byteAt bs 27)
                  (byteAt bs 28) (byteAt bs 29) (byteAt bs 30) (byteAt bs 31)]
    exact sum4_interleave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · dsimp only
    have hInterEq :
        (3 * (byteAt bs 0 + byteAt bs 1) + 2 * (byteAt bs 8 + byteAt bs 9) + (byteAt bs 16 + byteAt bs 17)) +
        (3 * (byteAt bs 2 + byteAt bs 3) + 2 * (byteAt bs 10 + byteAt bs 11) + (byteAt bs 18 + byteAt bs 19)) +
        (3 * (byteAt bs 4 + byteAt bs 5) + 2 * (byteAt bs 12 + byteAt bs 13) + (byteAt bs 20 + byteAt bs 21)) +
        (3 * (byteAt bs 6 + byteAt bs 7) + 2 * (byteAt bs 14 + byteAt bs 15) + (byteAt bs 22 + byteAt bs 23)) =
        3 * (byteAt bs 0 + byteAt bs 1 + byteAt bs 2 + byteAt bs 3 + byteAt bs 4 + byteAt bs 5 + byteAt bs 6 + byteAt bs 7) +
        2 * (byteAt bs 8 + byteAt bs 9 + byteAt bs 10 + byteAt bs 11 + byteAt bs 12 + byteAt bs 13 + byteAt bs 14 + byteAt bs 15) +
            (byteAt bs 16 + byteAt bs 17 + byteAt bs 18 + byteAt bs 19 + byteAt bs 20 + byteAt bs 21 + byteAt bs 22 + byteAt bs 23) := by
      rw [pair8_sum (byteAt bs 0), pair8_sum (byteAt bs 8), pair8_sum (byteAt bs 16)]
      exact inter321_shuffle _ _ _ _ _ _ _ _ _ _ _ _
    have hIntraEq :
        8 * (byteAt bs 0 + byteAt bs 8 + byteAt bs 16 + byteAt bs 24) +
        7 * (byteAt bs 1 + byteAt bs 9 + byteAt bs 17 + byteAt bs 25) +
        6 * (byteAt bs 2 + byteAt bs 10 + byteAt bs 18 + byteAt bs 26) +
        5 * (byteAt bs 3 + byteAt bs 11 + byteAt bs 19 + byteAt bs 27) +
        4 * (byteAt bs 4 + byteAt bs 12 + byteAt bs 20 + byteAt bs 28) +
        3 * (byteAt bs 5 + byteAt bs 13 + byteAt bs 21 + byteAt bs 29) +
        2 * (byteAt bs 6 + byteAt bs 14 + byteAt bs 22 + byteAt bs 30) +
        (byteAt bs 7 + byteAt bs 15 + byteAt bs 23 + byteAt bs 31) =
        (8 * byteAt bs 0 + 7 * byteAt bs 1 + 6 * byteAt bs 2 + 5 * byteAt bs 3 +
         4 * byteAt bs 4 + 3 * byteAt bs 5 + 2 * byteAt bs 6 + byteAt bs 7) +
        (8 * byteAt bs 8 + 7 * byteAt bs 9 + 6 * byteAt bs 10 + 5 * byteAt bs 11 +
         4 * byteAt bs 12 + 3 * byteAt bs 13 + 2 * byteAt bs 14 + byteAt bs 15) +
        (8 * byteAt bs 16 + 7 * byteAt bs 17 + 6 * byteAt bs 18 + 5 * byteAt bs 19 +
         4 * byteAt bs 20 + 3 * byteAt bs 21 + 2 * byteAt bs 22 + byteAt bs 23) +
        (8 * byteAt bs 24 + 7 * byteAt bs 25 + 6 * byteAt bs 26 + 5 * byteAt bs 27 +
         4 * byteAt bs 28 + 3 * byteAt bs 29 + 2 * byteAt bs 30 + byteAt bs 31) := by
      rw [pair8_wsum (byteAt bs 0), pair8_wsum (byteAt bs 8), pair8_wsum (byteAt bs 16), pair8_wsum (byteAt bs 24)]
      have h0 := wpair_shuffle 8 7 (byteAt bs 0) (byteAt bs 8) (byteAt bs 16) (byteAt bs 24)
                                   (byteAt bs 1) (byteAt bs 9) (byteAt bs 17) (byteAt bs 25)
      have h1 := wpair_shuffle 6 5 (byteAt bs 2) (byteAt bs 10) (byteAt bs 18) (byteAt bs 26)
                                   (byteAt bs 3) (byteAt bs 11) (byteAt bs 19) (byteAt bs 27)
      have h2 := wpair_shuffle 4 3 (byteAt bs 4) (byteAt bs 12) (byteAt bs 20) (byteAt bs 28)
                                   (byteAt bs 5) (byteAt bs 13) (byteAt bs 21) (byteAt bs 29)
      have h3 := wpair_shuffle 2 1 (byteAt bs 6) (byteAt bs 14) (byteAt bs 22) (byteAt bs 30)
                                   (byteAt bs 7) (byteAt bs 15) (byteAt bs 23) (byteAt bs 31)
      simp only [Nat.one_mul] at h3
      calc _ = (8 * (byteAt bs 0 + byteAt bs 8 + byteAt bs 16 + byteAt bs 24) +
                7 * (byteAt bs 1 + byteAt bs 9 + byteAt bs 17 + byteAt bs 25)) +
               (6 * (byteAt bs 2 + byteAt bs 10 + byteAt bs 18 + byteAt bs 26) +
                5 * (byteAt bs 3 + byteAt bs 11 + byteAt bs 19 + byteAt bs 27)) +
               (4 * (byteAt bs 4 + byteAt bs 12 + byteAt bs 20 + byteAt bs 28) +
                3 * (byteAt bs 5 + byteAt bs 13 + byteAt bs 21 + byteAt bs 29)) +
               (2 * (byteAt bs 6 + byteAt bs 14 + byteAt bs 22 + byteAt bs 30) +
                (byteAt bs 7 + byteAt bs 15 + byteAt bs 23 + byteAt bs 31)) := group8_pairs _ _ _ _ _ _ _ _
           _ = _ := by rw [h0, h1, h2, h3]; exact sum4_interleave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hInterEq, hIntraEq]
    exact combine_words4 s2 s1 _ _ _ _ _ _ _ _

/-! ============================================================================
    SECTION 3: 4096-Byte Chunk No-Overflow, All-Length RFC 1950 & KATs
    ============================================================================ -/

/-- For ANY `≤ 4096`-byte chunk (`128 × 32 B ≤ 5552`), starting from `s1, s2 < 65521`,
    BOTH `s1' < 2^21` AND `s2' < 2^32` — zero 32-bit overflow before the deferred `mod65521Fold2`! -/
theorem swar_chunk4096_no_u32_overflow (s1 s2 : Nat) (bs : List UInt8)
    (hs1 : s1 < ADLER_MOD) (hs2 : s2 < ADLER_MOD) (hlen : bs.length ≤ 4096) :
    (adler32Raw s1 s2 bs).1 < 2 ^ 21 ∧ (adler32Raw s1 s2 bs).2 < 2 ^ 32 := by
  have h := nmax_5552_no_u32_overflow s1 s2 bs hs1 hs2 (by omega)
  exact ⟨h.1, h.2.1⟩

/-- Run `k` sequential 32-byte SWAR iterations over `bs`. -/
def swarRunBlocks32 : Nat → Nat → Nat → List UInt8 → Nat × Nat
  | 0, s1, s2, _ => (s1, s2)
  | k + 1, s1, s2, bs =>
      let (s1', s2') := swarBlock32Step s1 s2 (bs.take 32)
      swarRunBlocks32 k s1' s2' (bs.drop 32)

theorem swarRunBlocks32_eq_adler32Raw (k s1 s2 : Nat) (bs : List UInt8)
    (hlen : bs.length = 32 * k) :
    swarRunBlocks32 k s1 s2 bs = adler32Raw s1 s2 bs := by
  induction k generalizing s1 s2 bs with
  | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; rfl
  | succ k ih =>
      unfold swarRunBlocks32
      have hTakeLen : (bs.take 32).length = 32 := by simp [List.length_take]; omega
      have hDropLen : (bs.drop 32).length = 32 * k := by simp [List.length_drop]; omega
      rw [swarBlock32_refines_adler32Raw s1 s2 (bs.take 32) hTakeLen]
      dsimp only
      rw [ih _ _ (bs.drop 32) hDropLen, ← adler32Raw_append, List.take_append_drop]

/-- Full chunked SWAR algorithm matching `kernels/crypto/adler32_swar.nssa`:
    processes `4096`-byte chunks (`128 × 32 B` SWAR + 2-stage `mod65521Fold2`),
    followed by tail `32 B` SWAR blocks + `< 32 B` scalar tail + final `mod65521Fold2`. -/
def adler32SwarAlgo : Nat → Nat → Nat → List UInt8 → Nat × Nat
  | 0, s1, s2, _ => (s1, s2)
  | fuel + 1, s1, s2, bs =>
      if bs.length ≥ 4096 then
        let chunk := bs.take 4096
        let rest  := bs.drop 4096
        let (s1', s2') := swarRunBlocks32 128 s1 s2 chunk
        adler32SwarAlgo fuel (mod65521Fold2 s1') (mod65521Fold2 s2') rest
      else
        let n32 := bs.length / 32
        let head := bs.take (32 * n32)
        let tail := bs.drop (32 * n32)
        let (s1m, s2m) := swarRunBlocks32 n32 s1 s2 head
        let (s1', s2') := adler32Raw s1m s2m tail
        (mod65521Fold2 s1', mod65521Fold2 s2')

private theorem adler32Raw_mod_step (s1 s2 : Nat) (xs ys : List UInt8) :
    adler32Mod ((adler32Raw s1 s2 xs).1 % ADLER_MOD) ((adler32Raw s1 s2 xs).2 % ADLER_MOD) ys =
      adler32Mod s1 s2 (xs ++ ys) := by
  rw [adler32Mod_eq_raw_mod, adler32Mod_eq_raw_mod, adler32Raw_append]
  let p := adler32Raw s1 s2 xs
  change ((adler32Raw (p.1 % ADLER_MOD) (p.2 % ADLER_MOD) ys).1 % ADLER_MOD,
          (adler32Raw (p.1 % ADLER_MOD) (p.2 % ADLER_MOD) ys).2 % ADLER_MOD) =
         ((adler32Raw p.1 p.2 ys).1 % ADLER_MOD,
          (adler32Raw p.1 p.2 ys).2 % ADLER_MOD)
  rw [adler32Raw_closed_form, adler32Raw_closed_form]
  apply Prod.ext
  · dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · dsimp only
    simp [Nat.add_mod, Nat.mul_mod]

/-- **Universal All-Length Soundness of `adler32_swar.nssa` (`adler32SwarAlgo_eq_adler32Mod`)**:
    For EVERY `s1 < 65521`, `s2 < 65521`, and EVERY arbitrary byte list `bs` of ANY length
    (with `fuel > bs.length`), `adler32SwarAlgo` computes the EXACT RFC 1950 `adler32Mod`! -/
theorem adler32SwarAlgo_eq_adler32Mod (fuel s1 s2 : Nat) (bs : List UInt8)
    (hfuel : bs.length < fuel) (hs1 : s1 < ADLER_MOD) (hs2 : s2 < ADLER_MOD) :
    adler32SwarAlgo fuel s1 s2 bs = adler32Mod s1 s2 bs := by
  induction fuel generalizing s1 s2 bs with
  | zero => omega
  | succ fuel ih =>
      unfold adler32SwarAlgo
      by_cases hge : bs.length ≥ 4096
      · simp only [hge, ↓reduceIte]
        have hChLen : (bs.take 4096).length = 4096 := by simp [List.length_take]; omega
        rw [swarRunBlocks32_eq_adler32Raw 128 s1 s2 (bs.take 4096) (by omega)]
        have hNoOv := swar_chunk4096_no_u32_overflow s1 s2 (bs.take 4096) hs1 hs2 (by omega)
        rw [mod65521Fold2_eq_mod _ (by omega), mod65521Fold2_eq_mod _ hNoOv.2]
        have hRestLt : (bs.drop 4096).length < fuel := by simp [List.length_drop]; omega
        have hModPos : 0 < ADLER_MOD := by decide
        rw [ih _ _ (bs.drop 4096) hRestLt (Nat.mod_lt _ hModPos) (Nat.mod_lt _ hModPos)]
        rw [adler32Raw_mod_step, List.take_append_drop]
      · simp only [hge, ↓reduceIte]
        have hHeadLen : (bs.take (32 * (bs.length / 32))).length = 32 * (bs.length / 32) := by
          simp [List.length_take]; omega
        rw [swarRunBlocks32_eq_adler32Raw (bs.length / 32) s1 s2 _ hHeadLen,
            ← adler32Raw_append, List.take_append_drop]
        have hNoOv := swar_chunk4096_no_u32_overflow s1 s2 bs hs1 hs2 (by omega)
        rw [mod65521Fold2_eq_mod _ (by omega), mod65521Fold2_eq_mod _ hNoOv.2,
            adler32Mod_eq_raw_mod]

/-- Full ABI wrapper matching `kernels/crypto/adler32_swar.nssa` (including `len > 1073741824 → -1`
    refusal and initial `(s1, s2)` mod-65521 normalization via `adler32InitUnpack`). -/
def adler32SwarAbi (init : BitVec 64) (bs : List UInt8) : BitVec 64 :=
  if 1073741824 < bs.length then BitVec.ofInt 64 (-1)
  else
    let (s1, s2) := adler32InitUnpack init
    let (r1, r2) := adler32SwarAlgo (bs.length + 1) s1 s2 bs
    BitVec.ofNat 64 (r2 * 65536 + r1)

/-- Fail-closed oversized input refusal (`len > 1073741824 → -1`). -/
theorem adler32SwarAbi_rejects_oversized (init : BitVec 64) (bs : List UInt8)
    (hOver : 1073741824 < bs.length) :
    adler32SwarAbi init bs = BitVec.ofInt 64 (-1) := by
  unfold adler32SwarAbi
  simp [hOver]

/-- Universal ABI equivalence: `adler32SwarAbi init bs = adler32Spec init bs`
    for ALL `init : BitVec 64` and ALL arbitrary byte lists `bs` with `bs.length ≤ 1073741824`,
    and matches `adler32AbiSpec` for EVERY length (including `> 1073741824 → -1`)! -/
theorem adler32SwarAbi_eq_adler32AbiSpec (mem : NobleBaseDefs.Mem) (io init len : BitVec 64) :
    let bs := (List.range len.toNat).map fun i => mem (io + BitVec.ofNat 64 i)
    adler32SwarAbi init bs = adler32AbiSpec mem io init len := by
  dsimp only
  unfold adler32SwarAbi adler32AbiSpec adler32Spec
  have hLen : ((List.range len.toNat).map fun i => mem (io + BitVec.ofNat 64 i)).length = len.toNat := by
    simp
  rw [hLen]
  by_cases hOver : 1073741824 < len.toNat
  · simp [hOver]
  · simp only [hOver, ↓reduceIte]
    unfold adler32InitUnpack
    dsimp only
    have hMod : ADLER_MOD = 65521 := rfl
    have hLt1 : (if init.toNat % 65536 ≥ ADLER_MOD then init.toNat % 65536 - ADLER_MOD else init.toNat % 65536) < ADLER_MOD := by
      have : init.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
      rw [hMod] at *; split <;> omega
    have hLt2 : (if (init.toNat / 65536) % 65536 ≥ ADLER_MOD then (init.toNat / 65536) % 65536 - ADLER_MOD else (init.toNat / 65536) % 65536) < ADLER_MOD := by
      have : (init.toNat / 65536) % 65536 < 65536 := Nat.mod_lt _ (by decide)
      rw [hMod] at *; split <;> omega
    rw [adler32SwarAlgo_eq_adler32Mod (len.toNat + 1) _ _ _ (by rw [hLen]; omega) hLt1 hLt2]

/-- Kernel-checked RFC 1950 KATs (`""`, `"Wikipedia"`, streaming `"Wiki" ++ "pedia"`). -/
def wikiSwarBytes : List UInt8 := [87, 105, 107, 105, 112, 101, 100, 105, 97]

theorem swar_rfc1950_kats :
    adler32SwarAbi 1#64 [] = 0x00000001#64 ∧
    adler32SwarAbi 1#64 wikiSwarBytes = 0x11E60398#64 ∧
    adler32SwarAbi (adler32SwarAbi 1#64 (wikiSwarBytes.take 4)) (wikiSwarBytes.drop 4) = 0x11E60398#64 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end NobleAdler32SwarProof

#print axioms NobleAdler32SwarProof.swar_hsum4_u64_exact
#print axioms NobleAdler32SwarProof.swar_even_odd_wsum_u64_exact
#print axioms NobleAdler32SwarProof.swarBlock32_refines_adler32Raw
#print axioms NobleAdler32SwarProof.swar_chunk4096_no_u32_overflow
#print axioms NobleAdler32SwarProof.adler32SwarAlgo_eq_adler32Mod
#print axioms NobleAdler32SwarProof.adler32SwarAbi_rejects_oversized
#print axioms NobleAdler32SwarProof.adler32SwarAbi_eq_adler32AbiSpec
#print axioms NobleAdler32SwarProof.swar_rfc1950_kats
