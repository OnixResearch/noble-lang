import NobleBlocksCuts

/-! # Initialized profile tables for the Blocks kernel

The scan builds, for every input index `i`, one bit in each of the two profile
tables: the low-nibble bucket of `a.x[i]` in the low plane and its high-nibble
bucket in the high plane.  Bit `i` of the flat table lives in byte `i/8` of the
bucket plane, at bit position `i%8`, for both the compact (one-byte) and the
full-width (eight-byte) write.  The invariant below records exactly the byte
values such writes produce, the store bounds, and the cleared padding. -/

set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

namespace Profile

/-! ## Generic byte and word reads -/

private theorem join_some {o : Option (Option UInt8)} {c : UInt8} (h : Option.join o = some c) :
    o = some (some c) := by
  cases o with
  | none => simp [Option.join] at h
  | some d =>
      cases d with
      | none => simp [Option.join] at h
      | some e => simpa [Option.join] using h

private theorem load_one {buf : Buf} {p : Nat} {c : UInt8} (h : buf[p]? = some (some c)) :
    loadBytes buf p 1 = some (byteW c) := by
  simp [loadBytes, h, byteW]

private theorem load_succ {buf : Buf} {p k : Nat} {c : UInt8} {v : W}
    (hb : buf[(p+k)]? = some (some c)) (hv : loadBytes buf p k = some v) :
    loadBytes buf p (k+1) = some (v ||| (byteW c <<< (8*k))) := by
  simp [loadBytes, hb, hv, byteW]

private theorem load_succ_inv {buf : Buf} {p k : Nat} {w : W}
    (h : loadBytes buf p (k+1) = some w) :
    ∃ c v, buf[p+k]? = some (some c) ∧ loadBytes buf p k = some v ∧
      w = v ||| (byteW c <<< (8*k)) := by
  simp only [loadBytes] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  rw [Option.pure_def] at h
  exact ⟨c, v, join_some hc, hv, by simpa [byteW] using h.symm⟩

private theorem byteW_high (c : UInt8) {i : Nat} (hi : 8 ≤ i) : (byteW c).getLsbD i = false := by
  have e : byteW c = BitVec.setWidth 64 c.toBitVec := rfl
  rw [e, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · have hge : c.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge c.toBitVec i (by simpa using hi)
    simp [h64, hge]
  · simp [h64]

private theorem byteW_low (c : UInt8) {i : Nat} (hi : i < 8) :
    (byteW c).getLsbD i = c.toBitVec.getLsbD i := by
  have e : byteW c = BitVec.setWidth 64 c.toBitVec := rfl
  rw [e, BitVec.getLsbD_setWidth]
  have h64 : i < 64 := by omega
  simp [h64]

private theorem byteW_trunc (w : W) (r : Nat) :
    byteW ((w >>> (8*r)).toNat.toUInt8) = (w >>> (8*r)) &&& 0xff := by
  apply BitVec.eq_of_toNat_eq
  simp only [byteW, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    UInt8.toNat_toBitVec, UInt8.toNat_ofNat']
  have h255 : (0xff : W).toNat = 255 := by decide
  rw [h255]
  have e1 : (255 : Nat) = 2^8 - 1 := by decide
  rw [e1, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (by have h := Nat.mod_lt (w.toNat >>> (8*r)) (by decide : 0 < 2^8); omega)]

private theorem byteW_and_ff (c : UInt8) : byteW c &&& 0xff = byteW c := by
  apply BitVec.eq_of_toNat_eq
  simp only [byteW, BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]

  have h255 : (0xff : W).toNat = 255 := by decide
  rw [h255]
  have e1 : (255 : Nat) = 2^8 - 1 := by decide
  rw [e1, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (by have := UInt8.toNat_lt c; omega),
      Nat.mod_eq_of_lt (by have := UInt8.toNat_lt c; omega)]

/-! ## Writes and their byte-level reads -/

private theorem writeBytes_succ (p : Nat) (v : W) (k : Nat) (buf : Buf) :
    writeBytes p v (k+1) buf =
      writeBytes p v k (buf.setIfInBounds (p+k) (some ((v >>> (8*k)).toNat.toUInt8))) := rfl

private theorem writeBytes_size (p : Nat) (v : W) : ∀ (n : Nat) (buf : Buf),
    (writeBytes p v n buf).size = buf.size
  | 0, _ => rfl
  | k+1, buf => by
      rw [writeBytes_succ, writeBytes_size p v k]
      simp [Array.size_setIfInBounds]

private theorem getElem?_writeBytes_other (p : Nat) (v : W) (buf : Buf) :
    ∀ (n i : Nat), (i < p ∨ p + n ≤ i) → (writeBytes p v n buf)[i]? = buf[i]?
  | 0, i, _ => rfl
  | k+1, i, h => by
      rw [writeBytes_succ]
      rw [getElem?_writeBytes_other p v (buf.setIfInBounds (p+k) (some ((v >>> (8*k)).toNat.toUInt8))) k i (by omega)]
      rw [Array.getElem?_setIfInBounds]
      have hne : ¬ (p + k = i) := by omega
      simp [hne]

private theorem getElem?_writeBytes_byte (p : Nat) (v : W) (buf : Buf) :
    ∀ (n r : Nat), p + n ≤ buf.size → r < n →
      (writeBytes p v n buf)[p+r]? = some (some ((v >>> (8*r)).toNat.toUInt8))
  | 0, r, _, hr => by omega
  | k+1, r, hb, hr => by
      rw [writeBytes_succ]
      by_cases hk : r = k
      · rw [hk]
        rw [getElem?_writeBytes_other p v (buf.setIfInBounds (p+k) (some ((v >>> (8*k)).toNat.toUInt8))) k (p+k) (by omega)]
        rw [Array.getElem?_setIfInBounds_self]
        have hlt : p + k < buf.size := by omega
        simp [hlt]
      · have hrk : r < k := by omega
        exact getElem?_writeBytes_byte p v (buf.setIfInBounds (p+k) (some ((v >>> (8*k)).toNat.toUInt8))) k r (by
          rw [Array.size_setIfInBounds]; omega) hrk

private theorem load_write_one {buf : Buf} {p : Nat} {v : W} (hb : p < buf.size) :
    loadBytes (writeBytes p v 1 buf) p 1 = some (byteW ((v >>> 0).toNat.toUInt8)) :=
  load_one (getElem?_writeBytes_byte p v buf 1 0 (by omega) (by omega))

private theorem load_write8_byte {buf : Buf} {p : Nat} {v : W} {r : Nat}
    (hb : p + 8 ≤ buf.size) (hr : r < 8) :
    loadBytes (writeBytes p v 8 buf) (p+r) 1 = some (byteW ((v >>> (8*r)).toNat.toUInt8)) :=
  load_one (getElem?_writeBytes_byte p v buf 8 r hb hr)

/-! ## Packing eight byte reads back into one word -/

private def packU (c : Nat → UInt8) : Nat → W
  | 0 => 0
  | k+1 => packU c k ||| (byteW (c k) <<< (8*k))

private theorem loadBytes_pack (p : Nat) (buf : Buf) (c : Nat → UInt8) :
    ∀ (n : Nat), (∀ r < n, buf[p+r]? = some (some (c r))) →
      loadBytes buf p n = some (packU c n)
  | 0, _ => rfl
  | k+1, h => by
      rw [load_succ (hb := h k (by omega))
        (hv := loadBytes_pack p buf c k (fun r hr => h r (by omega)))]
      rfl

private theorem packU_high (c : Nat → UInt8) :
    ∀ (n j : Nat), 8*n ≤ j → (packU c n).getLsbD j = false
  | 0, j, _ => by simp [packU]
  | k+1, j, h => by
      rw [packU, BitVec.getLsbD_or]
      rw [packU_high c k j (by omega)]
      rw [BitVec.getLsbD_shiftLeft]
      have h8k : ¬ j < 8*k := by omega
      by_cases h64 : j < 64
      · have hb : (byteW (c k)).getLsbD (j - 8*k) = false := byteW_high (c k) (by omega)
        simp [h8k, h64, hb]
      · simp [h8k, h64]

private theorem packU_bit (c : Nat → UInt8) :
    ∀ (n j : Nat), j < 8*n → j < 64 →
      (packU c n).getLsbD j = (byteW (c (j/8))).getLsbD (j%8)
  | 0, j, h, _ => by omega
  | k+1, j, hj, h64 => by
      rw [packU, BitVec.getLsbD_or]
      by_cases hk : j < 8*k
      · rw [packU_bit c k j hk h64, BitVec.getLsbD_shiftLeft]
        have h2 : decide (j < 8*k) = true := by simp [hk]
        rw [h2]
        simp
      · have hge : 8*k ≤ j := by omega
        rw [packU_high c k j hge]
        rw [BitVec.getLsbD_shiftLeft]
        have hidx : j - 8*k < 8 := by omega
        rw [byteW_low (c k) hidx]
        have h1 : decide (j < 64) = true := by simp [h64]
        have h2 : decide (j < 8*k) = false := by simp [hk]
        have hdiv : j / 8 = k := by omega
        have hmod : j % 8 = j - 8*k := by omega
        rw [h1, h2, hdiv, hmod]
        rw [byteW_low (c k) hidx]
        simp

private theorem packU_val (c : Nat → UInt8) {r : Nat} (hr : r < 8) :
    (packU c 8 >>> (8*r)) &&& 0xff = byteW (c r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have ff_eq : (0xff : W) = BitVec.ofNat 64 255 := rfl
  have hff : (0xff : W).getLsbD j = decide (j < 8) := by
    rw [ff_eq, BitVec.getLsbD_ofNat]
    have e : (255 : Nat) = 2^8 - 1 := rfl
    rw [e, Nat.testBit_two_pow_sub_one]
    by_cases h64 : j < 64
    · simp [h64]
    · have h8 : ¬ j < 8 := by omega
      simp [h64, h8]
  rw [hff]
  by_cases h8 : j < 8
  · have hidx : 8*r + j < 64 := by omega
    rw [packU_bit c 8 (8*r+j) (by omega) hidx]
    have hj8 : (8*r+j)/8 = r := by omega
    have hjm : (8*r+j)%8 = j := by omega
    rw [hj8, hjm]
    simp [h8]
  · have hb : (byteW (c r)).getLsbD j = false := byteW_high (c r) (by omega)
    simp [h8, hb]

private theorem packU_congr (f g : Nat → UInt8) :
    ∀ (n : Nat), (∀ s < n, f s = g s) → packU f n = packU g n
  | 0, _ => rfl
  | k+1, h => by
      rw [packU, packU, packU_congr f g k (fun s hs => h s (by omega)), h k (by omega)]

private theorem exists_bytes (p : Nat) (buf : Buf) :
    ∀ (n : Nat) {w : W}, loadBytes buf p n = some w →
      ∃ c, (∀ r < n, buf[p+r]? = some (some (c r))) ∧ w = packU c n
  | 0, w, h => by
      simp only [loadBytes, Option.some.injEq] at h
      subst h
      exact ⟨fun _ => 0, fun r hr => by omega, rfl⟩
  | k+1, w, h => by
      obtain ⟨ck, v, hb, hv, hw⟩ := load_succ_inv h
      obtain ⟨c', hc', hv'⟩ := exists_bytes p buf k hv
      refine ⟨fun r => if r = k then ck else c' r, ?_, ?_⟩
      · intro r hr
        by_cases hrk : r = k
        · subst hrk; simpa using hb
        · have hlt : r < k := by omega
          simpa [hrk] using hc' r hlt
      · rw [hw, hv']
        rw [show packU (fun r => if r = k then ck else c' r) (k+1)
              = packU (fun r => if r = k then ck else c' r) k ||| (byteW ((fun r => if r = k then ck else c' r) k) <<< (8*k)) from rfl]
        rw [packU_congr (fun r => if r = k then ck else c' r) c' k (fun s hs => by simp [show s ≠ k by omega])]
        simp

private theorem load_bytes_val {buf : Buf} {p : Nat} {w : W} (h : loadBytes buf p 8 = some w)
    {r : Nat} (hr : r < 8) :
    loadBytes buf (p+r) 1 = some ((w >>> (8*r)) &&& 0xff) := by
  obtain ⟨c, hc, hw⟩ := exists_bytes p buf 8 h
  rw [hw, packU_val c hr]
  exact load_one (hc r hr)

/-! ## Masks, buckets and the kept prefix -/

private theorem keep_bit (n m : Nat) (hn : n ≤ 64) :
    (keep n).getLsbD m = decide (m < n) := by
  rw [keep, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  have h : (64 - n) + m < 64 ↔ m < n := by
    constructor <;> intro h' <;> omega
  simp [h]

private theorem keep_zero : keep 0 = (0 : W) := by
  rw [keep, BitVec.ushiftRight_eq_zero (by omega)]
  rfl

private theorem keep_all : keep 64 = BitVec.allOnes 64 := by
  rw [keep, BitVec.ushiftRight_zero]

private def nib (hi : Bool) (c : UInt8) : Nat := if hi then highBucket c else lowBucket c

private def nibMask (hi : Bool) (xs : Bytes) (k : Nat) : W :=
  (BitVec.ofBoolListLE (xs.map fun c => nib hi c == k)).setWidth 64

private theorem column_getElem? (a : Call) (j m : Nat) (hm : m < 64) :
    (a.column j)[m]? = a.x[64*j + m]? := by
  simp only [Call.column]
  rw [List.getElem?_take]
  simp [List.getElem?_drop, hm]

private theorem nibMask_bit {hi : Bool} {xs : Bytes} {k m : Nat} (hm : m < 64) :
    (nibMask hi xs k).getLsbD m =
      (match xs[m]? with
       | some c => (nib hi c == k)
       | none => false) := by
  simp only [nibMask, BitVec.getLsbD_setWidth, hm, decide_true, Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : xs[m]? with
  | none => simp
  | some c => simp

/-! ## The profile-byte predicate -/

private def rowProc (i j : Nat) : Nat := min 64 (i - 64*j)

private def Hit (a : Call) (hi : Bool) (k g : Nat) : Bool :=
  match a.x[g]? with
  | some c => (nib hi c == k)
  | none => false

private def Want (a : Call) (i : Nat) (hi : Bool) (k q : Nat) : W :=
  (nibMask hi (a.column (q/8)) k &&& keep (rowProc i (q/8))) >>> (8*(q%8)) &&& 0xff


private theorem load_one_inv {buf : Buf} {p : Nat} {w : W}
    (h : loadBytes buf p 1 = some w) : ∃ c, buf[p]? = some (some c) ∧ w = byteW c := by
  obtain ⟨c, v, hb, hv, hw⟩ := load_succ_inv (k := 0) h
  simp only [loadBytes, Option.some.injEq] at hv
  subst hv
  exact ⟨c, hb, by simpa [byteW] using hw⟩

private theorem or_eq_zero_left {x y : W} (h : x ||| y = 0) : x = 0 :=
  (BitVec.or_eq_zero_iff.mp h).1

private theorem or_eq_zero_right {x y : W} (h : x ||| y = 0) : y = 0 :=
  (BitVec.or_eq_zero_iff.mp h).2

private theorem byteW_shift_zero (c : UInt8) {m : Nat} (hm : m + 8 ≤ 64) (h : byteW c <<< m = 0) :
    byteW c = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h0 : (0 : W).getLsbD i = false := BitVec.getLsbD_zero
  rw [h0]
  by_cases hi8 : i < 8
  · have hs : (byteW c <<< m).getLsbD (m+i) = (byteW c).getLsbD i := by
      rw [BitVec.getLsbD_shiftLeft]
      have h1 : m+i < 64 := by omega
      have h2 : ¬ m+i < m := by omega
      rw [show decide (m+i < 64) = true from by simp [h1],
          show decide (m+i < m) = false from by simp [h2]]
      rw [show m+i-m = i from by omega]
      simp
    rw [← hs, h]
    exact BitVec.getLsbD_zero
  · exact byteW_high c (by omega)

private theorem zero_byte_of_load (p : Nat) (buf : Buf) :
    ∀ (n r : Nat), n ≤ 8 → loadBytes buf p n = some 0 → r < n →
      loadBytes buf (p+r) 1 = some 0
  | 0, r, _, _, hr => by omega
  | k+1, r, hn, h, hr => by
      obtain ⟨c, v, hb, hv, hw⟩ := load_succ_inv h
      have hzw : v ||| (byteW c <<< (8*k)) = 0 := hw.symm
      have hv0 : v = 0 := or_eq_zero_left hzw
      have hs0 : byteW c <<< (8*k) = 0 := or_eq_zero_right hzw
      by_cases hrk : r = k
      · rw [hrk]
        rw [load_one hb]
        have hc0 : byteW c = 0 := byteW_shift_zero c (by omega) hs0
        rw [hc0]
      · have hlt : r < k := by omega
        exact zero_byte_of_load p buf k r (by omega) (by rw [hv0] at hv; exact hv) hlt

private theorem cleared_byte {buf : Buf} {W p : Nat} (hc : Cleared buf W) (hp : p < 8*W) :
    loadBytes buf p 1 = some 0 := by
  have hj : p / 8 < W := by omega
  have h := hc (p/8) hj
  have e : 8*(p/8) + p%8 = p := Nat.div_add_mod p 8
  rw [← e]
  exact zero_byte_of_load (8*(p/8)) buf 8 (p%8) (by omega) h (by omega)

private theorem cleared_region (a : Call) :
    8*(4*a.pitch + a.padding/8) = 32*a.pitch + a.padding := by
  by_cases h : a.m ≤ 30 <;> simp [Call.padding, h] <;> omega

private theorem Want_zero (a : Call) (hi : Bool) (k q : Nat) : Want a 0 hi k q = 0 := by
  rw [Want, show rowProc 0 (q/8) = 0 from by rw [rowProc]; omega, keep_zero]
  simp

private theorem x_length_le (a : Call) : a.x.length ≤ a.m := by
  simp [Call.x]
  omega

private theorem pitch_pos {a : Call} (hm : 4 ≤ a.m) : 0 < a.pitch := by
  by_cases h : a.m ≤ 30
  · simp [Call.pitch, h]; omega
  · simp [Call.pitch, h]
    show 0 < a.blocks
    rw [Call.blocks]; omega

private theorem div_flat {a : Call} (hp : 0 < a.pitch) (k q : Nat) (hq : q < a.pitch) :
    (k*a.pitch + q) / a.pitch = k ∧ (k*a.pitch + q) % a.pitch = q := by
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hq]
    omega
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

private theorem flat_eq_target {a : Call} (_hp : 0 < a.pitch) {p k q : Nat}
    (_hq : q < a.pitch) (hk : p / a.pitch = k) (hm : p % a.pitch = q) :
    p = k*a.pitch + q := by
  have e := Nat.div_add_mod p a.pitch
  rw [hk, hm, Nat.mul_comm] at e
  exact e.symm


private theorem nib_eq (c b : UInt8) :
    ((lowBucket c == lowBucket b) && (highBucket c == highBucket b)) = (c == b) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
  simp only [lowBucket, highBucket]
  constructor
  · rintro ⟨h1, h2⟩
    apply UInt8.toNat_inj.mp
    have e1 := Nat.div_add_mod c.toNat 16
    have e2 := Nat.div_add_mod b.toNat 16
    rw [h1, h2] at e1
    exact e1.symm.trans e2
  · intro h; subst h; simp

private def Exact (a : Call) (b : UInt8) (g : Nat) : Bool :=
  match a.x[g]? with
  | some c => (c == b)
  | none => false

private theorem eqMask_bit (a : Call) (b : UInt8) (j m : Nat) (hm : m < 64) :
    (eqMask (a.column j) b).getLsbD m = Exact a b (64*j+m) := by
  simp only [eqMask, BitVec.getLsbD_setWidth, hm, decide_true, Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [column_getElem? a j m hm]
  cases h : a.x[64*j+m]? with
  | none => simp [Exact, h]
  | some c => simp [Exact, h]

private theorem hit_and (a : Call) (b : UInt8) (g : Nat) :
    (Hit a false (lowBucket b) g && Hit a true (highBucket b) g) =
      (match a.x[g]? with
       | some c => (c == b)
       | none => false) := by
  cases h : a.x[g]? with
  | none => simp [Hit, h]
  | some c =>
      simp only [Hit, h]
      simpa [nib] using nib_eq c b

private def FVal (a : Call) (i : Nat) (f : Nat) : W :=
  if f < 16*a.pitch then Want a i false (f / a.pitch) (f % a.pitch)
  else if f < 32*a.pitch then Want a i true ((f - 16*a.pitch) / a.pitch) ((f - 16*a.pitch) % a.pitch)
  else 0

private structure Table (a : Call) (i : Nat) (buf : Buf) : Prop where
  size : buf.size = a.space
  low : ∀ p, p < 16*a.pitch → loadBytes buf p 1 = some (Want a i false (p / a.pitch) (p % a.pitch))
  high : ∀ p, p < 16*a.pitch →
    loadBytes buf (16*a.pitch + p) 1 = some (Want a i true (p / a.pitch) (p % a.pitch))
  pad : ∀ p, p < a.padding → loadBytes buf (32*a.pitch + p) 1 = some 0

private theorem Table.get {a : Call} {i : Nat} {buf : Buf} (h : Table a i buf) {f : Nat}
    (hf : f < 32*a.pitch + a.padding) : loadBytes buf f 1 = some (FVal a i f) := by
  rw [FVal]
  by_cases h1 : f < 16*a.pitch
  · rw [ite_eq_left h1]; exact h.low f h1
  · rw [ite_eq_right h1]
    by_cases h2 : f < 32*a.pitch
    · rw [ite_eq_left h2]
      have hfe : 16*a.pitch + (f - 16*a.pitch) = f := by omega
      have hget := h.high (f - 16*a.pitch) (by omega)
      rw [hfe] at hget
      exact hget
    · rw [ite_eq_right h2]
      have hfe : 32*a.pitch + (f - 32*a.pitch) = f := by omega
      have hget := h.pad (f - 32*a.pitch) (by omega)
      rw [hfe] at hget
      exact hget

private theorem Table.start {a : Call} {buf : Buf} (hsize : buf.size = a.space)
    (hc : Cleared buf (4*a.pitch + a.padding/8)) : Table a 0 buf := by
  refine ⟨hsize, ?_, ?_, ?_⟩
  · intro p hp
    rw [Want_zero]
    apply cleared_byte hc
    rw [cleared_region]; omega
  · intro p hp
    rw [Want_zero]
    apply cleared_byte hc
    rw [cleared_region]; omega
  · intro p hp
    apply cleared_byte hc
    rw [cleared_region]; omega



private theorem ff_bit (j : Nat) : (0xff : W).getLsbD j = decide (j < 8) := by
  have ff_eq : (0xff : W) = BitVec.ofNat 64 255 := rfl
  rw [ff_eq, BitVec.getLsbD_ofNat]
  have e : (255 : Nat) = 2^8 - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]
  by_cases h64 : j < 64
  · simp [h64]
  · have h8 : ¬ j < 8 := by omega
    simp [h64, h8]

private theorem Want_and_ff (a : Call) (i : Nat) (hi : Bool) (k q : Nat) :
    Want a i hi k q &&& 0xff = Want a i hi k q := by
  rw [Want, BitVec.and_assoc, BitVec.and_self]

private theorem rowProc_le (i j : Nat) : rowProc i j ≤ 64 := by
  rw [rowProc]; exact Nat.min_le_left _ _

private theorem Want_high (a : Call) (i : Nat) (hi : Bool) (k q : Nat) {j : Nat} (hj : 8 ≤ j) :
    (Want a i hi k q).getLsbD j = false := by
  rw [Want, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ff_bit]
  have h8 : ¬ j < 8 := by omega
  simp [h8]

private theorem Want_bit (a : Call) (i : Nat) (hi : Bool) (k q t : Nat) (ht : t < 8) :
    (Want a i hi k q).getLsbD t =
      (Hit a hi k (8*q+t) && decide (8*q+t < i)) := by
  have hm : 8*(q%8) + t < 64 := by omega
  rw [Want, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ff_bit]
  have ht8 : decide (t < 8) = true := by simp [ht]
  rw [ht8, Bool.and_true, BitVec.getLsbD_and]
  rw [nibMask_bit (xs := a.column (q/8)) hm]
  rw [keep_bit (rowProc i (q/8)) (8*(q%8)+t) (rowProc_le i (q/8))]
  have hcol : (a.column (q/8))[8*(q%8)+t]? = a.x[8*q+t]? := by
    rw [column_getElem? a (q/8) _ hm]
    congr 1
    omega
  rw [hcol]
  simp only [Hit]
  have hkeep : (8*(q%8)+t < rowProc i (q/8)) ↔ (8*q+t < i) := by
    rw [rowProc, Nat.lt_min]
    constructor
    · rintro ⟨h64, hsub⟩
      rw [Nat.lt_sub_iff_add_lt] at hsub
      omega
    · intro hlt
      constructor
      · omega
      · rw [Nat.lt_sub_iff_add_lt]; omega
  rw [show decide (8*(q%8)+t < rowProc i (q/8)) = decide (8*q+t < i) from decide_eq_decide.mpr hkeep]

private theorem one_shift_bit (n : Nat) (hn : n < 64) (j : Nat) :
    ((1 : W) <<< n).getLsbD j = decide (j = n) := by
  rw [BitVec.getLsbD_shiftLeft]
  have e1 : (1 : W) = BitVec.ofNat 64 1 := rfl
  rw [e1, BitVec.getLsbD_ofNat]
  have e2 : (1 : Nat) = 2^1 - 1 := rfl
  rw [e2, Nat.testBit_two_pow_sub_one]
  by_cases h64 : j < 64
  · have hdn : decide (j - n < 64) = true := by simp; omega
    by_cases hlt : j < n
    · have hne : j ≠ n := by omega
      simp [h64, hlt, hne]
    · have hge : n ≤ j := by omega
      have e : (j - n < 1) ↔ (j = n) := by
        constructor <;> intro h' <;> omega
      simp [h64, hlt, e, hdn]
  · have hne : j ≠ n := by omega
    simp [h64, hne]

private theorem Want_succ_same {a : Call} {i : Nat} {hi : Bool} {b : UInt8} (hx : a.x[i]? = some b) :
    Want a (i+1) hi (nib hi b) (i/8) =
      Want a i hi (nib hi b) (i/8) ||| ((1 : W) <<< (i%8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or]
  by_cases h8 : j < 8
  · rw [Want_bit a (i+1) hi (nib hi b) (i/8) j h8,
        Want_bit a i hi (nib hi b) (i/8) j h8,
        one_shift_bit (i%8) (by omega) j]
    by_cases hlt : j < i % 8
    · have e1 : 8*(i/8)+j < i := by omega
      have e2 : 8*(i/8)+j < i+1 := by omega
      have hne : ¬ (j = i%8) := by omega
      simp [e1, e2, hne]
    · by_cases heq : j = i % 8
      · have e : 8*(i/8)+j = i := by omega
        have hhit : Hit a hi (nib hi b) (8*(i/8)+j) = true := by
          rw [e]; simp [Hit, hx]
        rw [heq] at hhit ⊢
        rw [show 8*(i/8)+i%8 = i from by omega] at hhit
        rw [show 8*(i/8)+i%8 = i from by omega]
        simp [hhit]
      · have e1 : ¬ 8*(i/8)+j < i := by omega
        have e2 : ¬ 8*(i/8)+j < i+1 := by omega
        have hne : ¬ (j = i%8) := heq
        simp [e1, e2, hne]
  · rw [Want_high a (i+1) hi (nib hi b) (i/8) (by omega),
        Want_high a i hi (nib hi b) (i/8) (by omega),
        one_shift_bit (i%8) (by omega) j]
    have hne : ¬ (j = i % 8) := by omega
    simp [hne]

private theorem Want_succ_other_q {a : Call} {i : Nat} {q : Nat} {hi : Bool} {k : Nat}
    (hq : q ≠ i/8) :
    Want a (i+1) hi k q = Want a i hi k q := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h8 : j < 8
  · rw [Want_bit a (i+1) hi k q j h8, Want_bit a i hi k q j h8]
    have hii : (8*q+j < i+1) ↔ (8*q+j < i) := by
      constructor <;> intro h <;> omega
    rw [show decide (8*q+j < i+1) = decide (8*q+j < i) from decide_eq_decide.mpr hii]
  · rw [Want_high a (i+1) hi k q (by omega), Want_high a i hi k q (by omega)]

private theorem Want_succ_other_k {a : Call} {i : Nat} {hi : Bool} {b : UInt8} {k : Nat}
    (hx : a.x[i]? = some b) (hk : k ≠ nib hi b) :
    Want a (i+1) hi k (i/8) = Want a i hi k (i/8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h8 : j < 8
  · rw [Want_bit a (i+1) hi k (i/8) j h8, Want_bit a i hi k (i/8) j h8]
    by_cases heq : j = i % 8
    · rw [heq]
      rw [show 8*(i/8)+i%8 = i from by omega]
      have hfalse : Hit a hi k i = false := by
        simp [Hit, hx]
        simp [show ¬ (nib hi b = k) from fun h => hk h.symm]
      rw [hfalse]
      simp
    · have hii : (8*(i/8)+j < i+1) ↔ (8*(i/8)+j < i) := by
        constructor <;> intro h <;> omega
      rw [show decide (8*(i/8)+j < i+1) = decide (8*(i/8)+j < i) from decide_eq_decide.mpr hii]
  · rw [Want_high a (i+1) hi k (i/8) (by omega), Want_high a i hi k (i/8) (by omega)]

private theorem lowBucket_lt (b : UInt8) : lowBucket b < 16 := by
  rw [lowBucket]; exact Nat.mod_lt _ (by omega)

private theorem highBucket_lt (b : UInt8) : highBucket b < 16 := by
  rw [highBucket, Nat.div_lt_iff_lt_mul (by omega)]
  have := UInt8.toNat_lt b
  omega

private theorem pos_unit_le_pitch {a : Call} (_hm : 4 ≤ a.m) {i : Nat} (hi : i < a.m) :
    a.pos i + a.unitSize ≤ a.pitch := by
  by_cases h : a.m ≤ 30
  · simp [Call.pos, Call.unitSize, Call.pitch, h]
    omega
  · simp [Call.pos, Call.unitSize, Call.pitch, h]
    rw [Call.blocks]
    omega

private theorem lowPos_unit_le {a : Call} {i : Nat} {b : UInt8}
    (hp : a.pos i + a.unitSize ≤ a.pitch) :
    a.lowPos b i + a.unitSize ≤ 16*a.pitch := by
  have hb : lowBucket b * a.pitch ≤ 15 * a.pitch :=
    Nat.mul_le_mul_right _ (by have := lowBucket_lt b; omega)
  rw [Call.lowPos]
  omega

private theorem highPos_unit_le {a : Call} {i : Nat} {b : UInt8}
    (hp : a.pos i + a.unitSize ≤ a.pitch) :
    a.highPos b i + a.unitSize ≤ 32*a.pitch := by
  have hb : highBucket b * a.pitch ≤ 15 * a.pitch :=
    Nat.mul_le_mul_right _ (by have := highBucket_lt b; omega)
  rw [Call.highPos]
  omega

private theorem highPos_off_unit_le {a : Call} {i : Nat} {b : UInt8}
    (hp : a.pos i + a.unitSize ≤ a.pitch) :
    (a.highPos b i - 16*a.pitch) + a.unitSize ≤ 16*a.pitch := by
  have hb : highBucket b * a.pitch ≤ 15 * a.pitch :=
    Nat.mul_le_mul_right _ (by have := highBucket_lt b; omega)
  have hh : 16*a.pitch ≤ a.highPos b i := by rw [Call.highPos]; omega
  rw [Call.highPos]
  omega

private theorem unitSize_pos (a : Call) : 0 < a.unitSize := by
  by_cases h : a.m ≤ 30 <;> simp [Call.unitSize, h]

private theorem or_and_ff {x y : W} (hx : x &&& 0xff = x) :
    (x ||| y) &&& 0xff = x ||| (y &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, ff_bit, BitVec.getLsbD_or, BitVec.getLsbD_and, ff_bit]
  by_cases h8 : j < 8
  · simp [h8]
  · have hxff : x.getLsbD j = false := by
      have hcongr := congrArg (fun w : W => w.getLsbD j) hx
      rw [BitVec.getLsbD_and, ff_bit] at hcongr
      simpa [h8] using hcongr
    simp [h8, hxff]

private theorem one_shift_and_ff (n : Nat) (hn : n < 8) : ((1 : W) <<< n) &&& 0xff = (1 : W) <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, ff_bit, one_shift_bit n (by omega) j]
  by_cases h8 : j < 8
  · simp [h8]
  · have hne : j ≠ n := by omega
    simp [h8, hne]

private theorem ushift_or_ff (x y : W) (r : Nat) :
    ((x ||| y) >>> (8*r)) &&& 0xff = ((x >>> (8*r)) &&& 0xff) ||| ((y >>> (8*r)) &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ff_bit]
  by_cases h8 : j < 8
  · simp [h8]
  · simp [h8]

private theorem load8_pre {buf : Buf} {p : Nat} (h : ∀ r < 8, ∃ c, buf[p+r]? = some (some c)) :
    ∃ x, loadBytes buf p 8 = some x := by
  have go : ∀ n, n ≤ 8 → (∀ r < n, ∃ c, buf[p+r]? = some (some c)) →
      ∃ w, loadBytes buf p n = some w := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨0, rfl⟩
    | succ k ih =>
        intro hk hall
        obtain ⟨w, hw⟩ := ih (by omega) (fun r hr => hall r (by omega))
        obtain ⟨c, hc⟩ := hall k (by omega)
        exact ⟨w ||| (byteW c <<< (8*k)), load_succ hc hw⟩
  exact go 8 (by omega) h

private theorem post_byte8 {buf : Buf} {p : Nat} {v : W} (hb : p + 8 ≤ buf.size) {r : Nat} (hr : r < 8) :
    loadBytes (writeBytes p v 8 buf) (p+r) 1 = some ((v >>> (8*r)) &&& 0xff) := by
  rw [load_write8_byte hb hr, byteW_trunc]


private theorem byteW_zero (w : W) : byteW ((w >>> 0).toNat.toUInt8) = w &&& 0xff := by
  simpa using byteW_trunc w 0

private theorem Table.update_compact {a : Call} {i : Nat} {buf : Buf} {b : UInt8}
    (laws : MemoryRules) (h : Table a i buf) (hx : a.x[i]? = some b) (hm : 4 ≤ a.m)
    (h30 : a.m ≤ 30) (hlim : 32*a.pitch + a.padding ≤ a.space) :
    a.lowPos b i + a.unitSize ≤ a.space ∧ a.highPos b i + a.unitSize ≤ a.space ∧
    ∃ x y, loadBytes buf (a.lowPos b i) a.unitSize = some x ∧
      loadBytes buf (a.highPos b i) a.unitSize = some y ∧
      Table a (i+1) (writeBytes (a.highPos b i) (y ||| a.mark i) a.unitSize
        (writeBytes (a.lowPos b i) (x ||| a.mark i) a.unitSize buf)) := by
  have hunit : a.unitSize = 1 := by simp [Call.unitSize, h30]
  have hpos : a.pos i = i/8 := by simp [Call.pos, h30]
  have hmark : a.mark i = (1 : W) <<< (i%8) := by simp [Call.mark, h30]
  have hpad : a.padding = 8 := by simp [Call.padding, h30]
  have hi : i < a.m := by
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hx
    have := x_length_le a
    omega
  have hpitchpos : 0 < a.pitch := pitch_pos hm
  have hpu : a.pos i + a.unitSize ≤ a.pitch := pos_unit_le_pitch hm hi
  have hq : i/8 < a.pitch := by rw [← hpos]; omega
  have hlp : a.lowPos b i = lowBucket b * a.pitch + i/8 := by rw [Call.lowPos, hpos]
  have hhp : a.highPos b i = 16*a.pitch + (highBucket b * a.pitch + i/8) := by
    rw [Call.highPos, hpos]
    omega
  have hdivl := div_flat hpitchpos (lowBucket b) (i/8) hq
  have hdivh := div_flat hpitchpos (highBucket b) (i/8) hq
  have hl16 : a.lowPos b i + 1 ≤ 16*a.pitch := by
    simpa [hunit] using lowPos_unit_le (a := a) (i := i) (b := b) hpu
  have hh32 : a.highPos b i + 1 ≤ 32*a.pitch := by
    simpa [hunit] using highPos_unit_le (a := a) (i := i) (b := b) hpu
  have hhoff : (a.highPos b i - 16*a.pitch) + 1 ≤ 16*a.pitch := by
    simpa [hunit] using highPos_off_unit_le (a := a) (i := i) (b := b) hpu
  have hl16s : a.lowPos b i < 16*a.pitch := by omega
  have hhoffs : a.highPos b i - 16*a.pitch < 16*a.pitch := by omega
  have hsize : buf.size = a.space := h.size
  have hbl : a.lowPos b i < buf.size := by rw [hsize]; omega
  have hbh : a.highPos b i < buf.size := by rw [hsize]; omega
  have h16pos : 0 < 16*a.pitch := by omega
  rw [hunit, hmark]
  refine ⟨?bl, ?bh, ?ex⟩
  · omega
  · omega
  · refine ⟨Want a i false (lowBucket b) (i/8), Want a i true (highBucket b) (i/8), ?_, ?_, ?_⟩
    · have hget := h.low (a.lowPos b i) hl16s
      rw [hlp, hdivl.1, hdivl.2] at hget
      rw [hlp]
      exact hget
    · have hget := h.high (a.highPos b i - 16*a.pitch) hhoffs
      have haddr : 16*a.pitch + (a.highPos b i - 16*a.pitch) = a.highPos b i := by omega
      rw [haddr] at hget
      have he : a.highPos b i - 16*a.pitch = highBucket b * a.pitch + i/8 := by
        rw [hhp]; omega
      rw [he, hdivh.1, hdivh.2] at hget
      exact hget
    · have xv : W := Want a i false (lowBucket b) (i/8)
      have yv : W := Want a i true (highBucket b) (i/8)
      have hval_l : (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8))) &&& 0xff
          = Want a (i+1) false (lowBucket b) (i/8) := by
        rw [or_and_ff (Want_and_ff a i false (lowBucket b) (i/8)),
            one_shift_and_ff (i%8) (by omega)]
        have e : lowBucket b = nib false b := rfl
        rw [e, ← Want_succ_same (hi := false) hx]
      have hval_h : (Want a i true (highBucket b) (i/8) ||| ((1 : W) <<< (i%8))) &&& 0xff
          = Want a (i+1) true (highBucket b) (i/8) := by
        rw [or_and_ff (Want_and_ff a i true (highBucket b) (i/8)),
            one_shift_and_ff (i%8) (by omega)]
        have e : highBucket b = nib true b := rfl
        rw [e, ← Want_succ_same (hi := true) hx]
      refine ⟨?sz, ?lowc, ?highc, ?padc⟩
      · rw [writeBytes_size, writeBytes_size, hsize]
      · intro p hp
        by_cases hpl : p = a.lowPos b i
        · subst hpl
          rw [laws.preserve (a.highPos b i) (Want a i true (highBucket b) (i/8) ||| ((1 : W) <<< (i%8)))
                1 (writeBytes (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8))) 1 buf)
                (a.lowPos b i) 1 (Or.inr (by omega))]
          rw [load_write_one hbl]
          rw [show (a.lowPos b i) / a.pitch = lowBucket b from by rw [hlp, hdivl.1],
              show (a.lowPos b i) % a.pitch = i/8 from by rw [hlp, hdivl.2]]
          rw [byteW_zero, hval_l]
        · have hne_h : p < a.highPos b i := by omega
          have hread : loadBytes (writeBytes (a.highPos b i)
                (Want a i true (highBucket b) (i/8) ||| ((1 : W) <<< (i%8))) 1
                (writeBytes (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8))) 1 buf)) p 1
              = loadBytes buf p 1 := by
            rw [laws.preserve (a.highPos b i) (Want a i true (highBucket b) (i/8) ||| ((1 : W) <<< (i%8)))
                  1 (writeBytes (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8))) 1 buf)
                  p 1 (Or.inr (by omega))]
            rw [laws.preserve (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8)))
                  1 buf p 1 (by omega)]
          rw [hread, h.low p hp]
          have hgoal : Want a (i+1) false (p/a.pitch) (p%a.pitch) = Want a i false (p/a.pitch) (p%a.pitch) := by
            by_cases hq2 : p % a.pitch = i/8
            · have hk : p / a.pitch ≠ lowBucket b := by
                intro hk
                apply hpl
                rw [hlp]
                exact flat_eq_target hpitchpos hq hk hq2
              rw [hq2]
              exact Want_succ_other_k (hi := false) hx (by simpa [nib] using hk)
            · exact Want_succ_other_q hq2
          rw [hgoal]
      · intro p hp
        by_cases hph : 16*a.pitch + p = a.highPos b i
        · rw [hph]
          rw [load_write_one (by rw [writeBytes_size]; exact hbh)]
          have hpe : p = highBucket b * a.pitch + i/8 := by
            omega
          rw [hpe, hdivh.1, hdivh.2]
          rw [byteW_zero, hval_h]
        · have hne_l : a.lowPos b i < 16*a.pitch + p := by omega
          have hread : loadBytes (writeBytes (a.highPos b i)
                (Want a i true (highBucket b) (i/8) ||| ((1 : W) <<< (i%8))) 1
                (writeBytes (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8))) 1 buf))
                (16*a.pitch + p) 1 = loadBytes buf (16*a.pitch + p) 1 := by
            rw [laws.preserve (a.highPos b i) (Want a i true (highBucket b) (i/8) ||| ((1 : W) <<< (i%8)))
                  1 (writeBytes (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8))) 1 buf)
                  (16*a.pitch + p) 1 (by omega)]
            rw [laws.preserve (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8)))
                  1 buf (16*a.pitch + p) 1 (Or.inl (by omega))]
          rw [hread, h.high p hp]
          have hgoal : Want a (i+1) true (p/a.pitch) (p%a.pitch) = Want a i true (p/a.pitch) (p%a.pitch) := by
            by_cases hq2 : p % a.pitch = i/8
            · have hk : p / a.pitch ≠ highBucket b := by
                intro hk
                apply hph
                rw [hhp]
                have hpe : p = highBucket b * a.pitch + i/8 := flat_eq_target hpitchpos hq hk hq2
                omega
              rw [hq2]
              exact Want_succ_other_k (hi := true) hx (by simpa [nib] using hk)
            · exact Want_succ_other_q hq2
          rw [hgoal]
      · intro p hp
        rw [laws.preserve (a.highPos b i) (Want a i true (highBucket b) (i/8) ||| ((1 : W) <<< (i%8)))
              1 (writeBytes (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8))) 1 buf)
              (32*a.pitch + p) 1 (Or.inl (by omega))]
        rw [laws.preserve (a.lowPos b i) (Want a i false (lowBucket b) (i/8) ||| ((1 : W) <<< (i%8)))
              1 buf (32*a.pitch + p) 1 (Or.inl (by omega))]
        exact h.pad p hp


private theorem mark_byte_same (n : Nat) (hn : n < 64) :
    (((1 : W) <<< n) >>> (8*(n/8))) &&& 0xff = (1 : W) <<< (n%8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, one_shift_bit n hn, ff_bit,
      one_shift_bit (n%8) (by omega) j]
  by_cases h8 : j < 8
  · by_cases heq : j = n % 8
    · have e1 : decide (8*(n/8)+j = n) = true := by
        have h : 8*(n/8)+j = n := by omega
        simp [h]
      have e2 : decide (j = n%8) = true := by simp [heq]
      rw [e1, e2]
      simp [h8]
    · have e1 : decide (8*(n/8)+j = n) = false := by
        have h : ¬ (8*(n/8)+j = n) := by omega
        simp [h]
      have e2 : decide (j = n%8) = false := by simp [heq]
      rw [e1, e2]
      simp [h8]
  · have hjn : ¬ (j = n%8) := by omega
    have hne : ¬ (8*(n/8)+j = n) := by omega
    have e1 : decide (8*(n/8)+j = n) = false := by simp [hne]
    have e2 : decide (j = n%8) = false := by simp [hjn]
    rw [e1, e2]
    simp [h8]

private theorem mark_byte_other (n : Nat) (hn : n < 64) {r : Nat} (hr : r ≠ n/8) :
    (((1 : W) <<< n) >>> (8*r)) &&& 0xff = (0 : W) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, one_shift_bit n hn, ff_bit]
  have h0 : (0 : W).getLsbD j = false := BitVec.getLsbD_zero
  rw [h0]
  by_cases h8 : j < 8
  · have hne : ¬ (8*r+j = n) := by
      intro h
      apply hr
      omega
    simp [h8, hne]
  · simp [h8]

private theorem Table.update_wide {a : Call} {i : Nat} {buf : Buf} {b : UInt8}
    (laws : MemoryRules) (h : Table a i buf) (hx : a.x[i]? = some b) (hm : 4 ≤ a.m)
    (h30 : ¬ a.m ≤ 30) (hlim : 32*a.pitch + a.padding ≤ a.space) :
    a.lowPos b i + a.unitSize ≤ a.space ∧ a.highPos b i + a.unitSize ≤ a.space ∧
    ∃ x y, loadBytes buf (a.lowPos b i) a.unitSize = some x ∧
      loadBytes buf (a.highPos b i) a.unitSize = some y ∧
      Table a (i+1) (writeBytes (a.highPos b i) (y ||| a.mark i) a.unitSize
        (writeBytes (a.lowPos b i) (x ||| a.mark i) a.unitSize buf)) := by
  have hunit : a.unitSize = 8 := by simp [Call.unitSize, h30]
  have hpos : a.pos i = 8*(i/64) := by simp [Call.pos, h30]
  have hmark : a.mark i = (1 : W) <<< (i%64) := by simp [Call.mark, h30]
  have hpad : a.padding = 0 := by simp [Call.padding, h30]
  have hi : i < a.m := by
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hx
    have := x_length_le a
    omega
  have hpitchpos : 0 < a.pitch := pitch_pos hm
  have hpu : a.pos i + a.unitSize ≤ a.pitch := pos_unit_le_pitch hm hi
  have hq0 : 8*(i/64) < a.pitch := by rw [← hpos]; omega
  have hq8 : 8*(i/64) + 8 ≤ a.pitch := by rw [← hpos]; simpa [hunit] using hpu
  have hlp : a.lowPos b i = lowBucket b * a.pitch + 8*(i/64) := by rw [Call.lowPos, hpos]
  have hhp : a.highPos b i = 16*a.pitch + (highBucket b * a.pitch + 8*(i/64)) := by
    rw [Call.highPos, hpos]
    omega
  have hdivl := div_flat hpitchpos (lowBucket b) (8*(i/64)) hq0
  have hdivh := div_flat hpitchpos (highBucket b) (8*(i/64)) hq0
  have hl16 : a.lowPos b i + 8 ≤ 16*a.pitch := by
    simpa [hunit] using lowPos_unit_le (a := a) (i := i) (b := b) hpu
  have hh32 : a.highPos b i + 8 ≤ 32*a.pitch := by
    simpa [hunit] using highPos_unit_le (a := a) (i := i) (b := b) hpu
  have hhoff : (a.highPos b i - 16*a.pitch) + 8 ≤ 16*a.pitch := by
    simpa [hunit] using highPos_off_unit_le (a := a) (i := i) (b := b) hpu
  have hl16s : a.lowPos b i + 8 ≤ 16*a.pitch := hl16
  have hsize : buf.size = a.space := h.size
  have hbl8 : a.lowPos b i + 8 ≤ buf.size := by rw [hsize]; omega
  have hbh8 : a.highPos b i + 8 ≤ buf.size := by rw [hsize]; omega
  have hi8 : i/8 = 8*(i/64) + (i%64)/8 := by omega
  have hr0 : (i%64)/8 < 8 := by omega
  have hoffq : a.highPos b i - 16*a.pitch = highBucket b * a.pitch + 8*(i/64) := by
    rw [hhp]; omega
  have h16pos : 0 < 16*a.pitch := by omega
  rw [hunit, hmark]
  refine ⟨?bl, ?bh, ?ex⟩
  · omega
  · omega
  · -- assemble x and y
    have hxbytes : ∀ r, r < 8 → ∃ c, buf[(a.lowPos b i)+r]? = some (some c) := by
      intro r hr
      have hlt : a.lowPos b i + r < 16*a.pitch := by omega
      obtain ⟨c, hc, _⟩ := load_one_inv (h.low (a.lowPos b i + r) hlt)
      exact ⟨c, hc⟩
    have hybytes : ∀ r, r < 8 → ∃ c, buf[(a.highPos b i)+r]? = some (some c) := by
      intro r hr
      have hoff : a.highPos b i - 16*a.pitch + r < 16*a.pitch := by omega
      have hget := h.high (a.highPos b i - 16*a.pitch + r) hoff
      have he : 16*a.pitch + (a.highPos b i - 16*a.pitch + r) = a.highPos b i + r := by
        rw [hhp]; omega
      rw [he] at hget
      obtain ⟨c, hc, _⟩ := load_one_inv hget
      exact ⟨c, hc⟩
    obtain ⟨x, hx8⟩ := load8_pre hxbytes
    obtain ⟨y, hy8⟩ := load8_pre hybytes
    refine ⟨x, y, hx8, hy8, ?_⟩
    -- byte value helpers
    have xlow : ∀ r, r < 8 → (x >>> (8*r)) &&& 0xff = Want a i false (lowBucket b) (8*(i/64)+r) := by
      intro r hr
      have h1 := load_bytes_val hx8 hr
      have h2 : loadBytes buf (a.lowPos b i + r) 1 =
          some (Want a i false (lowBucket b) (8*(i/64)+r)) := by
        have hlt : a.lowPos b i + r < 16*a.pitch := by omega
        have hget := h.low (a.lowPos b i + r) hlt
        have hpe : a.lowPos b i + r = lowBucket b * a.pitch + (8*(i/64)+r) := by rw [hlp]; omega
        have hq' : 8*(i/64)+r < a.pitch := by omega
        have hd := div_flat hpitchpos (lowBucket b) (8*(i/64)+r) hq'
        rw [hpe, hd.1, hd.2] at hget
        rw [hpe]
        exact hget
      exact Option.some.inj (h1.symm.trans h2)
    have yhigh : ∀ r, r < 8 → (y >>> (8*r)) &&& 0xff = Want a i true (highBucket b) (8*(i/64)+r) := by
      intro r hr
      have h1 := load_bytes_val hy8 hr
      have h2 : loadBytes buf (a.highPos b i + r) 1 =
          some (Want a i true (highBucket b) (8*(i/64)+r)) := by
        have hoff : a.highPos b i - 16*a.pitch + r < 16*a.pitch := by omega
        have hget := h.high (a.highPos b i - 16*a.pitch + r) hoff
        have he : 16*a.pitch + (a.highPos b i - 16*a.pitch + r) = a.highPos b i + r := by
          rw [hhp]; omega
        rw [he] at hget
        have hpe : a.highPos b i - 16*a.pitch + r = highBucket b * a.pitch + (8*(i/64)+r) := by
          rw [hhp]; omega
        have hq' : 8*(i/64)+r < a.pitch := by omega
        have hd := div_flat hpitchpos (highBucket b) (8*(i/64)+r) hq'
        rw [hpe, hd.1, hd.2] at hget
        exact hget
      exact Option.some.inj (h1.symm.trans h2)
    refine ⟨?sz, ?lowc, ?highc, ?padc⟩
    · rw [writeBytes_size, writeBytes_size, hsize]
    · intro p hp
      -- low plane byte at p
      by_cases hin : a.lowPos b i ≤ p ∧ p < a.lowPos b i + 8
      · -- inside the low word
        have hr8 : p - a.lowPos b i < 8 := by omega
        have hpe : p = a.lowPos b i + (p - a.lowPos b i) := by omega
        have hb_inner : a.lowPos b i + 8 ≤ (buf).size := hbl8
        have hread1 : loadBytes (writeBytes (a.highPos b i) (y ||| ((1 : W) <<< (i%64))) 8
              (writeBytes (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf)) p 1
            = loadBytes (writeBytes (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf) p 1 := by
          rw [laws.preserve (a.highPos b i) (y ||| ((1 : W) <<< (i%64))) 8
                (writeBytes (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf) p 1 (Or.inr (by omega))]
        rw [hread1]
        have hpost : loadBytes (writeBytes (a.lowPos b i)
              (x ||| ((1 : W) <<< (i%64))) 8 buf) p 1
            = some (((x ||| ((1 : W) <<< (i%64))) >>> (8*(p - a.lowPos b i))) &&& 0xff) := by
          have h := post_byte8 (v := x ||| ((1 : W) <<< (i%64))) hb_inner hr8
          rwa [← hpe] at h
        rw [hpost]
        rw [ushift_or_ff]
        rw [xlow (p - a.lowPos b i) hr8]
        have hq' : 8*(i/64) + (p - a.lowPos b i) < a.pitch := by omega
        have hde := div_flat hpitchpos (lowBucket b) (8*(i/64) + (p - a.lowPos b i)) hq'
        have hpe2 : p = lowBucket b * a.pitch + (8*(i/64) + (p - a.lowPos b i)) := by
          rw [hlp]; omega
        have hpdiv : p / a.pitch = lowBucket b := by
          have := congrArg (fun x => x / a.pitch) hpe2
          rw [hde.1] at this
          exact this
        have hpmod : p % a.pitch = 8*(i/64) + (p - a.lowPos b i) := by
          have := congrArg (fun x => x % a.pitch) hpe2
          rw [hde.2] at this
          exact this
        rw [hpdiv, hpmod]
        by_cases hrk : p - a.lowPos b i = (i%64)/8
        · rw [hrk]
          have hidx : 8*(i/64) + (i%64)/8 = i/8 := hi8.symm
          rw [hidx, mark_byte_same (i%64) (by omega)]
          have hmod8 : (i%64)%8 = i%8 := by omega
          rw [hmod8]
          rw [show lowBucket b = nib false b from rfl, ← Want_succ_same (hi := false) hx]
        · have hqne : 8*(i/64) + (p - a.lowPos b i) ≠ i/8 := by omega
          rw [mark_byte_other (i%64) (by omega) (by omega)]
          simp
          rw [Want_succ_other_q (hi := false) hqne]
      · have hread : loadBytes (writeBytes (a.highPos b i) (y ||| ((1 : W) <<< (i%64))) 8
              (writeBytes (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf)) p 1 = loadBytes buf p 1 := by
          rw [laws.preserve (a.highPos b i) (y ||| ((1 : W) <<< (i%64))) 8
                (writeBytes (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf) p 1 (Or.inr (by omega))]
          rw [laws.preserve (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf p 1 (by omega)]
        rw [hread, h.low p hp]
        have hgoal : Want a (i+1) false (p/a.pitch) (p%a.pitch) = Want a i false (p/a.pitch) (p%a.pitch) := by
          by_cases hq2 : p % a.pitch = i/8
          · have hk : p / a.pitch ≠ lowBucket b := by
              intro hk
              have hpe : p = lowBucket b * a.pitch + i/8 := flat_eq_target hpitchpos
                (by omega : i/8 < a.pitch) hk hq2
              have : p = a.lowPos b i + (i%64)/8 := by rw [hlp]; omega
              exact hin ⟨by omega, by omega⟩
            rw [hq2]
            exact Want_succ_other_k (hi := false) hx (by simpa [nib] using hk)
          · exact Want_succ_other_q hq2
        rw [hgoal]
    · intro p hp
      by_cases hin : a.highPos b i - 16*a.pitch ≤ p ∧ p < a.highPos b i - 16*a.pitch + 8
      · have hr8 : p - (a.highPos b i - 16*a.pitch) < 8 := by omega
        have hpe : p = (a.highPos b i - 16*a.pitch) + (p - (a.highPos b i - 16*a.pitch)) := by omega
        have htarget : 16*a.pitch + p = a.highPos b i + (p - (a.highPos b i - 16*a.pitch)) := by
          rw [hhp]; omega
        have hb_outer : a.highPos b i + 8 ≤ (writeBytes (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf).size := by
          rw [writeBytes_size]; exact hbh8
        rw [htarget]
        rw [post_byte8 hb_outer hr8]
        rw [ushift_or_ff]
        rw [yhigh (p - (a.highPos b i - 16*a.pitch)) hr8]
        have hq' : 8*(i/64) + (p - (a.highPos b i - 16*a.pitch)) < a.pitch := by omega
        have hde := div_flat hpitchpos (highBucket b) (8*(i/64) + (p - (a.highPos b i - 16*a.pitch))) hq'
        have hpe2 : p = highBucket b * a.pitch + (8*(i/64) + (p - (a.highPos b i - 16*a.pitch))) := by
          rw [hhp]; omega
        have hpdiv : p / a.pitch = highBucket b := by
          have := congrArg (fun x => x / a.pitch) hpe2
          rw [hde.1] at this
          exact this
        have hpmod : p % a.pitch = 8*(i/64) + (p - (a.highPos b i - 16*a.pitch)) := by
          have := congrArg (fun x => x % a.pitch) hpe2
          rw [hde.2] at this
          exact this
        rw [hpdiv, hpmod]
        by_cases hrk : p - (a.highPos b i - 16*a.pitch) = (i%64)/8
        · rw [hrk]
          have hidx : 8*(i/64) + (i%64)/8 = i/8 := hi8.symm
          rw [hidx, mark_byte_same (i%64) (by omega)]
          have hmod8 : (i%64)%8 = i%8 := by omega
          rw [hmod8]
          rw [show highBucket b = nib true b from rfl, ← Want_succ_same (hi := true) hx]
        · have hqne : 8*(i/64) + (p - (a.highPos b i - 16*a.pitch)) ≠ i/8 := by omega
          rw [mark_byte_other (i%64) (by omega) (by omega)]
          simp
          rw [Want_succ_other_q (hi := true) hqne]
      · have hread : loadBytes (writeBytes (a.highPos b i) (y ||| ((1 : W) <<< (i%64))) 8
              (writeBytes (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf)) (16*a.pitch + p) 1
            = loadBytes buf (16*a.pitch + p) 1 := by
          rw [laws.preserve (a.highPos b i) (y ||| ((1 : W) <<< (i%64))) 8
                (writeBytes (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf) (16*a.pitch+p) 1 (by omega)]
          rw [laws.preserve (a.lowPos b i) (x ||| ((1 : W) <<< (i%64))) 8 buf (16*a.pitch+p) 1 (Or.inl (by omega))]
        rw [hread, h.high p hp]
        have hgoal : Want a (i+1) true (p/a.pitch) (p%a.pitch) = Want a i true (p/a.pitch) (p%a.pitch) := by
          by_cases hq2 : p % a.pitch = i/8
          · have hk : p / a.pitch ≠ highBucket b := by
              intro hk
              have hpe : p = highBucket b * a.pitch + i/8 := flat_eq_target hpitchpos
                (by omega : i/8 < a.pitch) hk hq2
              have : p = a.highPos b i - 16*a.pitch + (i%64)/8 := by rw [hhp]; omega
              exact hin ⟨by omega, by omega⟩
            rw [hq2]
            exact Want_succ_other_k (hi := true) hx (by simpa [nib] using hk)
          · exact Want_succ_other_q hq2
        rw [hgoal]
    · intro p hp
      omega


private theorem column_length_m {a : Call} (hxm : a.x.length = a.m) (j : Nat) :
    (a.column j).length = min 64 (a.m - 64*j) := by
  rw [Call.column, List.length_take, List.length_drop, hxm]

private theorem column_len8 {a : Call} (hxm : a.x.length = a.m) (j : Nat) :
    (a.column j).length ≤ 8*a.pitch := by
  rw [column_length_m hxm j]
  by_cases h : a.m ≤ 30
  · simp [Call.pitch, h]
    have : min 64 (a.m - 64*j) ≤ a.m := by omega
    have hm8 : a.m ≤ 8*((a.m+7)/8) := by omega
    omega
  · simp [Call.pitch, h]
    have hb1 : 1 ≤ a.blocks := by rw [Call.blocks]; omega
    have hp8 : 8 ≤ a.pitch := by
      simp [Call.pitch, h]
      omega
    have hmin : min 64 (a.m - 64*j) ≤ 64 := Nat.min_le_left _ _
    have h64 : 64 ≤ 8*a.pitch := by omega
    omega

private theorem word_bound_low {a : Call} {b : UInt8} {j : Nat} (hj : j < a.blocks) :
    lowBucket b * a.pitch + 8*j + 8 ≤ 32*a.pitch + a.padding := by
  have hb : lowBucket b * a.pitch ≤ 15 * a.pitch :=
    Nat.mul_le_mul_right _ (by have := lowBucket_lt b; omega)
  by_cases h : a.m ≤ 30
  · have hb1 : a.blocks = 1 := by rw [Call.blocks]; omega
    rw [hb1] at hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    simp [Call.padding, h]
    omega
  · have : 8*j + 8 ≤ a.pitch := by
      simp [Call.pitch, h]
      omega
    simp [Call.padding, h]
    omega

private theorem word_bound_high {a : Call} {b : UInt8} {j : Nat} (hj : j < a.blocks) :
    16*a.pitch + highBucket b * a.pitch + 8*j + 8 ≤ 32*a.pitch + a.padding := by
  have hb : highBucket b * a.pitch ≤ 15 * a.pitch :=
    Nat.mul_le_mul_right _ (by have := highBucket_lt b; omega)
  by_cases h : a.m ≤ 30
  · have hb1 : a.blocks = 1 := by rw [Call.blocks]; omega
    rw [hb1] at hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    simp [Call.padding, h]
    omega
  · have : 8*j + 8 ≤ a.pitch := by
      simp [Call.pitch, h]
      omega
    simp [Call.padding, h]
    omega

private theorem quarter_low {a : Call} (hm : 4 ≤ a.m) (hxm : a.x.length = a.m) {j m' : Nat}
    (hj : j < a.blocks) (hm' : m' < (a.column j).length) :
    8*j + m'/8 < a.pitch := by
  have hlen : (a.column j).length = min 64 (a.m - 64*j) := column_length_m hxm j
  rw [hlen] at hm'
  by_cases h : a.m ≤ 30
  · have hb1 : a.blocks = 1 := by rw [Call.blocks]; omega
    rw [hb1] at hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    simp [Call.pitch, h]
    have hm8 : a.m ≤ 8*((a.m+7)/8) := by omega
    omega
  · have h8 : 8*j + 8 ≤ a.pitch := by
      simp [Call.pitch, h]
      omega
    have hm8 : m' / 8 < 8 := by omega
    omega

private theorem quarter_high {a : Call} (hm : 4 ≤ a.m) (hxm : a.x.length = a.m) {j m' : Nat}
    (hj : j < a.blocks) (hm' : m' < (a.column j).length) :
    8*j + m'/8 < a.pitch := quarter_low hm hxm hj hm'

private theorem nibMask_col (a : Call) (hi : Bool) (k : Nat) (j m : Nat) (hm : m < 64) :
    (nibMask hi (a.column j) k).getLsbD m = Hit a hi k (64*j+m) := by
  rw [nibMask_bit (xs := a.column j) (k := k) (m := m) hm]
  rw [column_getElem? a j m hm]
  cases h : a.x[64*j+m]? with
  | none => simp [Hit, h]
  | some c => simp [Hit, h]

private theorem Table.done {a : Call} (laws : MemoryRules) (hv : a.valid = true) (hm : 4 ≤ a.m)
    {buf : Buf} (h : Table a a.m buf) : Lookup a buf := by
  intro b j hj
  have hxm : a.x.length = a.m := (laws.extent hv).1
  have hlen : (a.column j).length = min 64 (a.m - 64*j) := column_length_m hxm j
  have hrow : rowProc a.m j = (a.column j).length := by rw [rowProc, hlen]
  have hlen8 : (a.column j).length ≤ 8*a.pitch := column_len8 hxm j
  have hpitchpos : 0 < a.pitch := pitch_pos hm
  -- low word
  have hlo_bytes : ∀ r < 8, ∃ c, buf[(lowBucket b * a.pitch + 8*j) + r]? = some (some c) := by
    intro r hr
    have hf : lowBucket b * a.pitch + 8*j + r < 32*a.pitch + a.padding := by
      have := word_bound_low (a := a) (b := b) (j := j) hj; omega
    obtain ⟨c, hc, _⟩ := load_one_inv (h.get hf)
    exact ⟨c, hc⟩
  obtain ⟨lo, hlo8⟩ := load8_pre hlo_bytes
  obtain ⟨c, hc, hpack⟩ := exists_bytes (lowBucket b * a.pitch + 8*j) buf 8 hlo8
  have hcval : ∀ r < 8, byteW (c r) = FVal a a.m ((lowBucket b * a.pitch + 8*j) + r) := by
    intro r hr
    have h1 := load_one (hc r hr)
    have h2 := h.get (f := (lowBucket b * a.pitch + 8*j) + r) (by
      have := word_bound_low (a := a) (b := b) (j := j) hj; omega)
    exact Option.some.inj (h1.symm.trans h2)
  have lo_bit : ∀ m' < 64, lo.getLsbD m' =
      (FVal a a.m ((lowBucket b * a.pitch + 8*j) + m'/8)).getLsbD (m'%8) := by
    intro m' hm64
    rw [hpack, packU_bit c 8 m' (by omega) hm64, hcval (m'/8) (by omega)]
  have lo_small : ∀ m' < (a.column j).length, lo.getLsbD m' =
      (nibMask false (a.column j) (lowBucket b)).getLsbD m' := by
    intro m' hm'
    rw [lo_bit m' (by omega)]
    have hr : m'/8 < 8 := by omega
    have hq : 8*j + m'/8 < a.pitch := quarter_low hm hxm hj hm'
    have hp : (lowBucket b * a.pitch + 8*j) + m'/8
        = lowBucket b * a.pitch + (8*j + m'/8) := by omega
    have hkey : (lowBucket b * a.pitch + 8*j) + m'/8 < 16*a.pitch := by
      have hb : lowBucket b * a.pitch ≤ 15*a.pitch :=
        Nat.mul_le_mul_right _ (by have := lowBucket_lt b; omega)
      omega
    rw [FVal, ite_eq_left hkey]
    rw [hp]
    have hd := div_flat hpitchpos (lowBucket b) (8*j + m'/8) hq
    rw [hd.1, hd.2]
    rw [Want_bit a a.m false (lowBucket b) (8*j + m'/8) (m'%8) (by omega)]
    have hidx : 8*(8*j + m'/8) + m'%8 = 64*j + m' := by omega
    rw [hidx]
    have hdec : 64*j + m' < a.m := by
      have h2 : m' < min 64 (a.m - 64*j) := by rw [← hlen]; exact hm'
      rw [Nat.lt_min] at h2
      omega
    rw [show decide (64*j + m' < a.m) = true from by simp [hdec], Bool.and_true]
    rw [nibMask_col a false (lowBucket b) j m' (by omega)]
  -- high word
  have hhi_bytes : ∀ r < 8, ∃ c, buf[(16*a.pitch + highBucket b * a.pitch + 8*j) + r]? = some (some c) := by
    intro r hr
    have hf : 16*a.pitch + highBucket b * a.pitch + 8*j + r < 32*a.pitch + a.padding := by
      have := word_bound_high (a := a) (b := b) (j := j) hj; omega
    obtain ⟨c, hc, _⟩ := load_one_inv (h.get hf)
    exact ⟨c, hc⟩
  obtain ⟨hi, hhi8⟩ := load8_pre hhi_bytes
  obtain ⟨d, hd, hdpack⟩ := exists_bytes (16*a.pitch + highBucket b * a.pitch + 8*j) buf 8 hhi8
  have hdval : ∀ r < 8, byteW (d r) = FVal a a.m ((16*a.pitch + highBucket b * a.pitch + 8*j) + r) := by
    intro r hr
    have h1 := load_one (hd r hr)
    have h2 := h.get (f := (16*a.pitch + highBucket b * a.pitch + 8*j) + r) (by
      have := word_bound_high (a := a) (b := b) (j := j) hj; omega)
    exact Option.some.inj (h1.symm.trans h2)
  have hi_bit : ∀ m' < 64, hi.getLsbD m' =
      (FVal a a.m ((16*a.pitch + highBucket b * a.pitch + 8*j) + m'/8)).getLsbD (m'%8) := by
    intro m' hm64
    rw [hdpack, packU_bit d 8 m' (by omega) hm64, hdval (m'/8) (by omega)]
  have hi_small : ∀ m' < (a.column j).length, hi.getLsbD m' =
      (nibMask true (a.column j) (highBucket b)).getLsbD m' := by
    intro m' hm'
    rw [hi_bit m' (by omega)]
    have hr : m'/8 < 8 := by omega
    have hq : 8*j + m'/8 < a.pitch := quarter_high hm hxm hj hm'
    have hp0 : (16*a.pitch + highBucket b * a.pitch + 8*j) + m'/8
        = 16*a.pitch + (highBucket b * a.pitch + (8*j + m'/8)) := by omega
    have hkey : ¬ ((16*a.pitch + highBucket b * a.pitch + 8*j) + m'/8 < 16*a.pitch) := by omega
    have hkey2 : (16*a.pitch + highBucket b * a.pitch + 8*j) + m'/8 < 32*a.pitch := by
      have hb : highBucket b * a.pitch ≤ 15*a.pitch :=
        Nat.mul_le_mul_right _ (by have := highBucket_lt b; omega)
      omega
    rw [FVal, ite_eq_right hkey, ite_eq_left hkey2]
    rw [hp0]
    have hdq : (16*a.pitch + (highBucket b * a.pitch + (8*j + m'/8)) - 16*a.pitch)
        = highBucket b * a.pitch + (8*j + m'/8) := by omega
    rw [hdq]
    have hd := div_flat hpitchpos (highBucket b) (8*j + m'/8) hq
    rw [hd.1, hd.2]
    rw [Want_bit a a.m true (highBucket b) (8*j + m'/8) (m'%8) (by omega)]
    have hidx : 8*(8*j + m'/8) + m'%8 = 64*j + m' := by omega
    rw [hidx]
    have hdec : 64*j + m' < a.m := by
      have h2 : m' < min 64 (a.m - 64*j) := by rw [← hlen]; exact hm'
      rw [Nat.lt_min] at h2
      omega
    rw [show decide (64*j + m' < a.m) = true from by simp [hdec], Bool.and_true]
    rw [nibMask_col a true (highBucket b) j m' (by omega)]
  refine ⟨lo, hi, hlo8, hhi8, ?_⟩
  rw [← hrow]
  apply BitVec.eq_of_getLsbD_eq
  intro m' hm64
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases hlt : m' < (a.column j).length
  · have hk : (keep (rowProc a.m j)).getLsbD m' = true := by
      rw [keep_bit _ _ (rowProc_le a.m j)]; simp [hrow, hlt]
    rw [hk, lo_small m' hlt, hi_small m' hlt,
        nibMask_col a false (lowBucket b) j m' (by omega),
        nibMask_col a true (highBucket b) j m' (by omega),
        hit_and, eqMask_bit a b j m' (by omega)]
    simp [Exact]
  · have hk : (keep (rowProc a.m j)).getLsbD m' = false := by
      rw [keep_bit _ _ (rowProc_le a.m j)]; simp [hrow, hlt]
    rw [hk]
    simp


private theorem limit_le {a : Call} (hm : 4 ≤ a.m) : 32*a.pitch + a.padding ≤ a.space := by
  by_cases h : a.m ≤ 30
  · simp [Call.pitch, Call.padding, Call.space, h]
    omega
  · simp [Call.pitch, Call.padding, Call.space, h]
    rw [Call.blocks]
    omega

private theorem Table.update {a : Call} {i : Nat} {buf : Buf} {b : UInt8}
    (laws : MemoryRules) (h : Table a i buf) (hx : a.x[i]? = some b) (hm : 4 ≤ a.m)
    (hlim : 32*a.pitch + a.padding ≤ a.space) :
    a.lowPos b i + a.unitSize ≤ a.space ∧ a.highPos b i + a.unitSize ≤ a.space ∧
    ∃ x y, loadBytes buf (a.lowPos b i) a.unitSize = some x ∧
      loadBytes buf (a.highPos b i) a.unitSize = some y ∧
      Table a (i+1) (writeBytes (a.highPos b i) (y ||| a.mark i) a.unitSize
        (writeBytes (a.lowPos b i) (x ||| a.mark i) a.unitSize buf)) := by
  by_cases h30 : a.m ≤ 30
  · exact Table.update_compact laws h hx hm h30 hlim
  · exact Table.update_wide laws h hx hm h30 hlim

/-- Every valid call with at least four source bytes has the two-nibble
profile table the kernel's scan loop initializes and updates. -/
private theorem profileRules (laws : MemoryRules) {a : Call} (hv : a.valid = true) (hm : 4 ≤ a.m) :
    ∃ seen, ProfileRules a seen := by
  refine ⟨Table a, ?_, ?_, ?_, ?_⟩
  · exact limit_le hm
  · intro buf hsize hc
    exact Table.start hsize hc
  · intro i buf b hseen hx
    exact Table.update laws hseen hx hm (limit_le hm)
  · intro buf hseen
    exact Table.done laws hv hm hseen

end Profile

theorem profileRules (laws : MemoryRules) {a : Call} (hv : a.valid = true) (hm : 4 ≤ a.m) :
    ∃ seen, ProfileRules a seen :=
  Profile.profileRules laws hv hm

end NobleByteLev.Blocks.Native
