import NobleBlocksCuts

/-! The machine's memory laws, derived from the concrete byte array, heap
split and little-endian helpers used by `advance`.  Everything here is a
consequence of `Call.valid` and the definitions in `NobleBlocksMachine`; no
extra assumption is introduced. -/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

/-! ### Components of `Call.valid` -/

private theorem v_xmem {a : Call} (h : a.valid = true) :
    a.xo + a.m ≤ a.input.size := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem v_ymem {a : Call} (h : a.valid = true) :
    a.yo + a.n ≤ a.input.size := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem v_ctx {a : Call} (h : a.valid = true) :
    a.ctx.toNat + (16 + a.space) ≤ 2^64 := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem v_io {a : Call} (h : a.valid = true) :
    a.io.toNat + a.input.size ≤ 2^64 := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem v_apart1 {a : Call} (h : a.valid = true) :
    apart (a.ctx.toNat) (16 + a.space) (a.io.toNat) a.input.size = true := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hap,_,_⟩ := h
  exact hap

/-! ### Little-endian array helpers -/

private theorem toNat_sixteen : (16 : W).toNat = 16 := rfl

private theorem add_mod {x y : Nat} (h : x + y < 2^64) :
    ((x % 2^64) + y) % 2^64 = x + y := by
  have h1 : (x % 2^64 + y) < 2^64 := by
    have := Nat.mod_le x (2^64); omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : x % 2^64 = x := Nat.mod_eq_of_lt (by omega)
  rw [h2]

private theorem w_toNat (n : Nat) (h : n < 2^64) : (w n).toNat = n := by
  simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem writeBytes_size (i : Nat) (v : W) : ∀ (n : Nat) (buf : Buf),
    (writeBytes i v n buf).size = buf.size := by
  intro n
  induction n with
  | zero => intro buf; rfl
  | succ n ih =>
    intro buf
    rw [writeBytes, ih, Array.size_setIfInBounds]

private theorem writeBytes_get_of_lt (i : Nat) (v : W) : ∀ (n : Nat) (buf : Buf) (j : Nat),
    j < i → (writeBytes i v n buf)[j]? = buf[j]? := by
  intro n
  induction n with
  | zero => intro buf j hj; rfl
  | succ n ih =>
    intro buf j hj
    rw [writeBytes, ih (buf.setIfInBounds (i+n) (some ((v >>> (8*n)).toNat.toUInt8))) j hj,
      Array.getElem?_setIfInBounds]
    have hne : ¬ (i + n = j) := by omega
    simp [hne]

private theorem writeBytes_get_of_le (i : Nat) (v : W) : ∀ (n : Nat) (buf : Buf) (j : Nat),
    i + n ≤ j → (writeBytes i v n buf)[j]? = buf[j]? := by
  intro n
  induction n with
  | zero => intro buf j hj; rfl
  | succ n ih =>
    intro buf j hj
    rw [writeBytes, ih (buf.setIfInBounds (i+n) (some ((v >>> (8*n)).toNat.toUInt8))) j (by omega),
      Array.getElem?_setIfInBounds]
    have hne : ¬ (i + n = j) := by omega
    simp [hne]

private theorem writeBytes_get_written (i : Nat) (v : W) : ∀ (n : Nat) (buf : Buf) (k : Nat),
    k < n → i + n ≤ buf.size →
    (writeBytes i v n buf)[i+k]? = some (some ((v >>> (8*k)).toNat.toUInt8)) := by
  intro n
  induction n with
  | zero => intro buf k hk hb; omega
  | succ n ih =>
    intro buf k hk hb
    rw [writeBytes]
    by_cases hkn : k < n
    · exact ih (buf.setIfInBounds (i+n) (some ((v >>> (8*n)).toNat.toUInt8))) k hkn (by
        rw [Array.size_setIfInBounds]; omega)
    · have hk' : k = n := by omega
      subst k
      rw [writeBytes_get_of_le i v n
        (buf.setIfInBounds (i+n) (some ((v >>> (8*n)).toNat.toUInt8))) (i+n) (by omega)]
      rw [Array.getElem?_setIfInBounds]
      have hlt : i+n < buf.size := by omega
      simp [hlt]

private theorem loadBytes_congr_on {buf buf' : Buf} : ∀ (i : Nat) (k : Nat),
    (∀ p, i ≤ p → p < i+k → buf[p]? = buf'[p]?) →
    loadBytes buf i k = loadBytes buf' i k := by
  intro i k
  induction k generalizing i with
  | zero => intro h; rfl
  | succ k ih =>
    intro h
    rw [loadBytes, loadBytes]
    have hb : buf[i+k]? = buf'[i+k]? := h (i+k) (by omega) (by omega)
    rw [hb, ih i (fun p hp hpk => h p (by omega) (by omega))]

/-! ### Little-endian round trip -/

private theorem byteTerm_bits (v : W) (k j : Nat) (hj : j < 64) :
    ((((v >>> (8*k)).toNat.toUInt8).toBitVec.setWidth 64) <<< (8*k)).getLsbD j =
      (decide (8*k ≤ j) && decide (j < 8*k + 8) && v.getLsbD j) := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hj, Bool.true_and]
  by_cases h : j < 8*k
  · simp [h, Nat.not_le.mpr h]
  have ge := Nat.le_of_not_lt h
  rw [decide_eq_false h, Bool.not_false, Bool.true_and, BitVec.getLsbD_setWidth,
    decide_eq_true (show j - 8*k < 64 by omega), Bool.true_and,
    ← BitVec.testBit_toNat, UInt8.toNat_toBitVec]
  change (((v >>> (8*k)).toNat % 2^8).testBit (j - 8*k)) = _
  rw [Nat.testBit_mod_two_pow, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight,
      BitVec.testBit_toNat, show 8*k + (j - 8*k) = j by omega,
      decide_eq_true ge, Bool.true_and]
  simp [show j - 8*k < 8 ↔ j < 8*k + 8 by omega]

private theorem loadBytes_writeBytes_eight (i : Nat) (v : W) (buf : Buf)
    (hb : i + 8 ≤ buf.size) : loadBytes (writeBytes i v 8 buf) i 8 = some v := by
  -- The first k bytes determine precisely the low 8*k bits. No hypothesis
  -- about the old contents or initialisation of the destination is needed.
  have h : ∀ k, k ≤ 8 → ∃ x, loadBytes (writeBytes i v 8 buf) i k = some x ∧
      ∀ j, j < 64 → x.getLsbD j = (decide (j < 8*k) && v.getLsbD j) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, rfl, fun j _ => by simp⟩
    | succ k ih =>
      obtain ⟨x,prev,bits⟩ := ih (by omega)
      rw [loadBytes, writeBytes_get_written i v 8 buf k (by omega) hb, prev]
      refine ⟨x ||| (((v >>> (8*k)).toNat.toUInt8).toBitVec.setWidth 64 <<< (8*k)),rfl,?_⟩
      intro j hj
      rw [BitVec.getLsbD_or, bits j hj, byteTerm_bits v k j hj]
      by_cases lo : j < 8*k
      · simp [lo, Nat.not_le.mpr lo, show j < 8*(k+1) by omega]
      · simp [lo, Nat.le_of_not_lt lo, Nat.mul_add]
  obtain ⟨x,hx,bits⟩ := h 8 (by decide)
  refine hx.trans (congrArg some (BitVec.eq_of_getLsbD_eq ?_))
  intro j hj
  rw [bits j hj, decide_eq_true (show j < 8*8 by omega), Bool.true_and]

private theorem loadBytes_writeBytes_disjoint (i : Nat) (v : W) (n : Nat) (buf : Buf)
    (j m : Nat) (h : i+n ≤ j ∨ j+m ≤ i) :
    loadBytes (writeBytes i v n buf) j m = loadBytes buf j m := by
  apply loadBytes_congr_on
  intro p hpj hpm
  rcases h with h | h
  · exact writeBytes_get_of_le i v n buf p (by omega)
  · exact writeBytes_get_of_lt i v n buf p (by omega)

/-! ### Address arithmetic -/

private theorem base_addr {a : Call} (hv : a.valid = true) {i : Nat} (hi : i < a.space) :
    (a.base + w i).toNat = a.ctx.toNat + 16 + i := by
  have hc := v_ctx hv
  have hi64 : i < 2^64 := by omega
  simp only [Call.base, BitVec.toNat_add, w_toNat i hi64, toNat_sixteen]
  rw [add_mod (by omega)]

private theorem xptr_addr {a : Call} (hv : a.valid = true) {i : Nat} (hi : i < a.m) :
    (a.xptr + w i).toNat = a.io.toNat + a.xo + i := by
  have hm := v_xmem hv
  have hio := v_io hv
  have hi64 : i < 2^64 := by omega
  have hx64 : a.xo < 2^64 := by omega
  simp only [Call.xptr, BitVec.toNat_add, w_toNat i hi64, w_toNat a.xo hx64]
  rw [add_mod (by omega)]

private theorem yptr_addr {a : Call} (hv : a.valid = true) {i : Nat} (hi : i < a.n) :
    (a.yptr + w i).toNat = a.io.toNat + a.yo + i := by
  have hn := v_ymem hv
  have hio := v_io hv
  have hi64 : i < 2^64 := by omega
  have hy64 : a.yo < 2^64 := by omega
  simp only [Call.yptr, BitVec.toNat_add, w_toNat i hi64, w_toNat a.yo hy64]
  rw [add_mod (by omega)]

/-! ### Input byte reads -/

private theorem x_get {a : Call} {i : Nat} {b : UInt8} (hx : a.x[i]? = some b) :
    i < a.m ∧ a.input[a.xo + i]? = some b := by
  unfold Call.x at hx
  rw [List.getElem?_take] at hx
  split at hx
  · rename_i hi
    rw [List.getElem?_drop, Array.getElem?_toList] at hx
    exact ⟨hi, hx⟩
  · cases hx

private theorem y_get {a : Call} {i : Nat} {b : UInt8} (hy : a.y[i]? = some b) :
    i < a.n ∧ a.input[a.yo + i]? = some b := by
  unfold Call.y at hy
  rw [List.getElem?_take] at hy
  split at hy
  · rename_i hi
    rw [List.getElem?_drop, Array.getElem?_toList] at hy
    exact ⟨hi, hy⟩
  · cases hy

private theorem readX (a : Call) (hv : a.valid = true) (s : Cpu) {i : Nat} {b : UInt8}
    (hx : a.x[i]? = some b) : loadHeap a s (a.xptr + w i) true = some (byteW b) := by
  obtain ⟨hi, hin⟩ := x_get hx
  have hm := v_xmem hv
  have hj := xptr_addr hv hi
  have hio : a.io.toNat ≤ a.io.toNat + a.xo + i := by omega
  have hlt : a.io.toNat + a.xo + i < a.io.toNat + a.input.size := by omega
  have hsub : a.io.toNat + a.xo + i - a.io.toNat = a.xo + i := by omega
  simp only [loadHeap, hj, hio, hlt, hsub, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ite_true, ite_false]
  simp [hin, Option.map, byteW]

private theorem readY (a : Call) (hv : a.valid = true) (s : Cpu) {i : Nat} {b : UInt8}
    (hy : a.y[i]? = some b) : loadHeap a s (a.yptr + w i) true = some (byteW b) := by
  obtain ⟨hi, hin⟩ := y_get hy
  have hn := v_ymem hv
  have hj := yptr_addr hv hi
  have hio : a.io.toNat ≤ a.io.toNat + a.yo + i := by omega
  have hlt : a.io.toNat + a.yo + i < a.io.toNat + a.input.size := by omega
  have hsub : a.io.toNat + a.yo + i - a.io.toNat = a.yo + i := by omega
  simp only [loadHeap, hj, hio, hlt, hsub, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ite_true, ite_false]
  simp [hin, Option.map, byteW]

/-! ### Scratch reads and writes -/

private theorem readScratch {a : Call} (hv : a.valid = true) (s : Cpu) {i : Nat}
    (hi : i < a.space) (byte : Bool) :
    loadHeap a s (a.base + w i) byte = loadBytes s.scratch i (if byte then 1 else 8) := by
  have hc := v_ctx hv
  have hio := v_io hv
  have hj := base_addr hv hi
  have hlt64 : a.ctx.toNat + 16 + i < 2^64 := by omega
  have hne : a.ctx.toNat + 16 + i ≠ a.ctx.toNat := by omega
  have hne8 : a.ctx.toNat + 16 + i ≠ a.ctx.toNat + 8 := by omega
  have hge : a.ctx.toNat + 16 ≤ a.ctx.toNat + 16 + i := by omega
  have hsub : a.ctx.toNat + 16 + i - (a.ctx.toNat + 16) = i := by omega
  have hap : a.ctx.toNat + (16 + a.space) ≤ a.io.toNat ∨
      a.io.toNat + a.input.size ≤ a.ctx.toNat := by
    have h := v_apart1 hv
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  have hnotin : ¬ (a.io.toNat ≤ a.ctx.toNat + 16 + i ∧
      a.ctx.toNat + 16 + i < a.io.toNat + a.input.size) := by
    omega
  cases byte <;>
    simp only [loadHeap, hj, hne, hne8, hge, hnotin, hsub, beq_iff_eq, Bool.and_eq_true,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq]

private theorem storeScratch {a : Call} (hv : a.valid = true) (s : Cpu)
    (sz : s.scratch.size = a.space) (i : Nat) (v : W) (byte : Bool)
    (h : i + (if byte then 1 else 8) ≤ a.space) :
    storeHeap a s (a.base + w i) v byte =
      {s with scratch := writeBytes i v (if byte then 1 else 8) s.scratch} := by
  have hk : 1 ≤ (if byte then 1 else 8) := by cases byte <;> simp
  have hi : i < a.space := by omega
  have hj := base_addr hv hi
  have hstart : a.ctx.toNat + 16 ≤ a.ctx.toNat + 16 + i := by omega
  have hend : a.ctx.toNat + 16 + i + (if byte then 1 else 8) ≤
      a.ctx.toNat + 16 + s.scratch.size := by
    rw [sz]; omega
  have hsub : a.ctx.toNat + 16 + i - (a.ctx.toNat + 16) = i := by omega
  simp only [storeHeap, hj]
  rw [ite_eq_left (by simp [hstart, hend]), hsub]

/-! ### The exported laws -/

private theorem valid_x_len {a : Call} (h : a.valid = true) : a.x.length = a.m := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  simp only [Call.x, List.length_take, List.length_drop, Array.length_toList]
  omega

private theorem valid_y_len {a : Call} (h : a.valid = true) : a.y.length = a.n := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  simp only [Call.y, List.length_take, List.length_drop, Array.length_toList]
  omega

private theorem valid_m_le {a : Call} (h : a.valid = true) : a.m ≤ a.n := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem valid_n_bound {a : Call} (h : a.valid = true) : a.n ≤ 1073741823 := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem valid_extent {a : Call} (h : a.valid = true) :
    a.x.length = a.m ∧ a.y.length = a.n ∧ a.m ≤ a.n ∧ a.n ≤ 1073741823 :=
  ⟨valid_x_len h, valid_y_len h, valid_m_le h, valid_n_bound h⟩

theorem memoryRules : MemoryRules where
  extent := by
    intro a h
    exact valid_extent h
  readX := by
    intro a hv s i b hx
    exact readX a hv s hx
  readY := by
    intro a hv s i b hy
    exact readY a hv s hy
  read := by
    intro a hv s i hi byte
    exact readScratch hv s hi byte
  store := by
    intro a hv s sz i v byte h
    exact storeScratch hv s sz i v byte h
  size := by
    intro i v n buf
    exact writeBytes_size i v n buf
  roundtrip := by
    intro i v buf h
    exact loadBytes_writeBytes_eight i v buf h
  preserve := by
    intro i v n buf j m h
    exact loadBytes_writeBytes_disjoint i v n buf j m h

end NobleByteLev.Blocks.Native
