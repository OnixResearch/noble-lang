import NobleNativeMachine

/-! Memory laws for every layout, derived from `valid` and the concrete byte
array, heap split and little-endian helpers in `NobleNativeMachine`. No extra
assumption is introduced. -/
set_option autoImplicit false
namespace NobleByteLev.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem

abbrev Buf := Array (Option UInt8)

/-! ### Components of `valid` -/

section
variable {L : Layout} {a : Call}

theorem valid_xmem (h : valid L a = true) : a.xo + a.m ≤ a.input.size := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem valid_ymem (h : valid L a = true) : a.yo + a.n ≤ a.input.size := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem valid_ctx (h : valid L a = true) : a.ctx.toNat + (16 + L.space a.m) ≤ 2^64 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem valid_io (h : valid L a = true) : a.io.toNat + a.input.size ≤ 2^64 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem valid_apart (h : valid L a = true) :
    apart (a.ctx.toNat) (16 + L.space a.m) (a.io.toNat) a.input.size = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hap,_,_⟩ := h
  exact hap

theorem valid_regs (h : valid L a = true) :
    (a.regs .rdx).toNat = a.m ∧ (a.regs .rcx).toNat = a.n := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨by omega, by omega⟩

theorem valid_extent (h : valid L a = true) :
    a.x.length = a.m ∧ a.y.length = a.n ∧ a.m ≤ a.n ∧ a.n ≤ 1073741823 := by
  have hx := valid_xmem h
  have hy := valid_ymem h
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Call.x, Call.y, List.length_take, List.length_drop, Array.length_toList]
  omega

end

/-! ### Little-endian array helpers -/

private theorem add_mod {x y : Nat} (h : x + y < 2^64) :
    ((x % 2^64) + y) % 2^64 = x + y := by
  have h1 : (x % 2^64 + y) < 2^64 := by
    have := Nat.mod_le x (2^64); omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : x % 2^64 = x := Nat.mod_eq_of_lt (by omega)
  rw [h2]

theorem w_toNat (n : Nat) (h : n < 2^64) : (w n).toNat = n := by
  simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem writeBytes_size (i : Nat) (v : W) : ∀ (n : Nat) (buf : Buf),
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

theorem loadBytes_congr_on {buf buf' : Buf} : ∀ (i : Nat) (k : Nat),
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

/-- Writing eight bytes and reading them back returns the word, whatever the
old contents or initialisation of the destination. -/
theorem roundtrip8 (i : Nat) (v : W) (buf : Buf)
    (hb : i + 8 ≤ buf.size) : loadBytes (writeBytes i v 8 buf) i 8 = some v := by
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

theorem preserve (i : Nat) (v : W) (n : Nat) (buf : Buf)
    (j m : Nat) (h : i+n ≤ j ∨ j+m ≤ i) :
    loadBytes (writeBytes i v n buf) j m = loadBytes buf j m := by
  apply loadBytes_congr_on
  intro p hpj hpm
  rcases h with h | h
  · exact writeBytes_get_of_le i v n buf p (by omega)
  · exact writeBytes_get_of_lt i v n buf p (by omega)

/-! ### Address arithmetic -/

section
variable {L : Layout} {a : Call}

theorem base_addr (hv : valid L a = true) {i : Nat} (hi : i < L.space a.m) :
    (a.base + w i).toNat = a.ctx.toNat + 16 + i := by
  have hc := valid_ctx hv
  have hi64 : i < 2^64 := by omega
  simp only [Call.base, BitVec.toNat_add, w_toNat i hi64, show (16 : W).toNat = 16 from rfl]
  rw [add_mod (by omega)]

theorem xptr_addr (hv : valid L a = true) {i : Nat} (hi : i < a.m) :
    (a.xptr + w i).toNat = a.io.toNat + a.xo + i := by
  have hm := valid_xmem hv
  have hio := valid_io hv
  have hi64 : i < 2^64 := by omega
  have hx64 : a.xo < 2^64 := by omega
  simp only [Call.xptr, BitVec.toNat_add, w_toNat i hi64, w_toNat a.xo hx64]
  rw [add_mod (by omega)]

theorem yptr_addr (hv : valid L a = true) {i : Nat} (hi : i < a.n) :
    (a.yptr + w i).toNat = a.io.toNat + a.yo + i := by
  have hn := valid_ymem hv
  have hio := valid_io hv
  have hi64 : i < 2^64 := by omega
  have hy64 : a.yo < 2^64 := by omega
  simp only [Call.yptr, BitVec.toNat_add, w_toNat i hi64, w_toNat a.yo hy64]
  rw [add_mod (by omega)]

end

/-! ### Header and input reads -/

theorem readXo (a : Call) (s : Cpu) : loadHeap a s a.ctx false = some (w a.xo) := by
  simp [loadHeap, w]

theorem readYo {L : Layout} {a : Call} (hv : valid L a = true) (s : Cpu) :
    loadHeap a s (a.ctx + 8) false = some (w a.yo) := by
  have hc := valid_ctx hv
  have h8 : (a.ctx + 8).toNat = a.ctx.toNat + 8 := by
    simp only [BitVec.toNat_add, show (8 : W).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [loadHeap, h8]
  simp [w]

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

def byteW (b : UInt8) : W := b.toBitVec.setWidth 64

theorem readX {L : Layout} {a : Call} (hv : valid L a = true) (s : Cpu) {i : Nat} {b : UInt8}
    (hx : a.x[i]? = some b) : loadHeap a s (a.xptr + w i) true = some (byteW b) := by
  obtain ⟨hi, hin⟩ := x_get hx
  have hm := valid_xmem hv
  have hj := xptr_addr hv hi
  have hio : a.io.toNat ≤ a.io.toNat + a.xo + i := by omega
  have hlt : a.io.toNat + a.xo + i < a.io.toNat + a.input.size := by omega
  have hsub : a.io.toNat + a.xo + i - a.io.toNat = a.xo + i := by omega
  simp only [loadHeap, hj, hio, hlt, hsub, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ite_true, ite_false]
  simp [hin, Option.map, byteW]

theorem readY {L : Layout} {a : Call} (hv : valid L a = true) (s : Cpu) {i : Nat} {b : UInt8}
    (hy : a.y[i]? = some b) : loadHeap a s (a.yptr + w i) true = some (byteW b) := by
  obtain ⟨hi, hin⟩ := y_get hy
  have hn := valid_ymem hv
  have hj := yptr_addr hv hi
  have hio : a.io.toNat ≤ a.io.toNat + a.yo + i := by omega
  have hlt : a.io.toNat + a.yo + i < a.io.toNat + a.input.size := by omega
  have hsub : a.io.toNat + a.yo + i - a.io.toNat = a.yo + i := by omega
  simp only [loadHeap, hj, hio, hlt, hsub, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ite_true, ite_false]
  simp [hin, Option.map, byteW]

/-! ### Scratch reads and writes -/

theorem readScratch {L : Layout} {a : Call} (hv : valid L a = true) (s : Cpu) {i : Nat}
    (hi : i < L.space a.m) (byte : Bool) :
    loadHeap a s (a.base + w i) byte = loadBytes s.scratch i (if byte then 1 else 8) := by
  have hc := valid_ctx hv
  have hio := valid_io hv
  have hj := base_addr hv hi
  have hne : a.ctx.toNat + 16 + i ≠ a.ctx.toNat := by omega
  have hne8 : a.ctx.toNat + 16 + i ≠ a.ctx.toNat + 8 := by omega
  have hge : a.ctx.toNat + 16 ≤ a.ctx.toNat + 16 + i := by omega
  have hsub : a.ctx.toNat + 16 + i - (a.ctx.toNat + 16) = i := by omega
  have hap : a.ctx.toNat + (16 + L.space a.m) ≤ a.io.toNat ∨
      a.io.toNat + a.input.size ≤ a.ctx.toNat := by
    have h := valid_apart hv
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  have hnotin : ¬ (a.io.toNat ≤ a.ctx.toNat + 16 + i ∧
      a.ctx.toNat + 16 + i < a.io.toNat + a.input.size) := by
    omega
  cases byte <;>
    simp only [loadHeap, hj, hne, hne8, hge, hnotin, hsub, beq_iff_eq, Bool.and_eq_true,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq]

theorem storeScratch {L : Layout} {a : Call} (hv : valid L a = true) (s : Cpu)
    (sz : s.scratch.size = L.space a.m) (i : Nat) (v : W) (byte : Bool)
    (h : i + (if byte then 1 else 8) ≤ L.space a.m) :
    storeHeap a s (a.base + w i) v byte =
      {s with scratch := writeBytes i v (if byte then 1 else 8) s.scratch} := by
  have hk : 1 ≤ (if byte then 1 else 8) := by cases byte <;> simp
  have hi : i < L.space a.m := by omega
  have hj := base_addr hv hi
  have hstart : a.ctx.toNat + 16 ≤ a.ctx.toNat + 16 + i := by omega
  have hend : a.ctx.toNat + 16 + i + (if byte then 1 else 8) ≤
      a.ctx.toNat + 16 + s.scratch.size := by
    rw [sz]; omega
  have hsub : a.ctx.toNat + 16 + i - (a.ctx.toNat + 16) = i := by omega
  simp only [storeHeap, hj]
  rw [ite_eq_left (by simp [hstart, hend]), hsub]

/-! ### Accesses of any width -/

/-- Scratch writes of any width; `storeScratch` is the one- and eight-byte case. -/
theorem storeScratchN {L : Layout} {a : Call} (hv : valid L a = true) (s : Cpu)
    (sz : s.scratch.size = L.space a.m) (i : Nat) (v : W) (n : Nat) (hn : 1 ≤ n)
    (h : i + n ≤ L.space a.m) :
    storeAt a s (a.base + w i) v n = {s with scratch := writeBytes i v n s.scratch} := by
  have hi : i < L.space a.m := by omega
  have hj := base_addr hv hi
  have hstart : a.ctx.toNat + 16 ≤ a.ctx.toNat + 16 + i := by omega
  have hend : a.ctx.toNat + 16 + i + n ≤ a.ctx.toNat + 16 + s.scratch.size := by
    rw [sz]; omega
  have hsub : a.ctx.toNat + 16 + i - (a.ctx.toNat + 16) = i := by omega
  simp only [storeAt, hj]
  rw [ite_eq_left (by simp [hstart, hend]), hsub]

/-- Scratch reads of any width. -/
theorem readScratchN {L : Layout} {a : Call} (hv : valid L a = true) (s : Cpu) {i : Nat}
    (hi : i < L.space a.m) (n : Nat) : loadAt a s (a.base + w i) n = loadBytes s.scratch i n := by
  have hc := valid_ctx hv
  have hj := base_addr hv hi
  have hne : a.ctx.toNat + 16 + i ≠ a.ctx.toNat := by omega
  have hne8 : a.ctx.toNat + 16 + i ≠ a.ctx.toNat + 8 := by omega
  have hge : a.ctx.toNat + 16 ≤ a.ctx.toNat + 16 + i := by omega
  have hsub : a.ctx.toNat + 16 + i - (a.ctx.toNat + 16) = i := by omega
  have hap : a.ctx.toNat + (16 + L.space a.m) ≤ a.io.toNat ∨
      a.io.toNat + a.input.size ≤ a.ctx.toNat := by
    have h := valid_apart hv
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  have hnotin : ¬ (a.io.toNat ≤ a.ctx.toNat + 16 + i ∧
      a.ctx.toNat + 16 + i < a.io.toNat + a.input.size) := by
    omega
  simp only [loadAt, hj, hne, hne8, hge, hsub, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    and_false, ite_false, ite_true]
  rw [ite_eq_right (by omega)]

/-- Input reads of up to four bytes. -/
theorem readInputN {L : Layout} {a : Call} (hv : valid L a = true) (s : Cpu) {i n : Nat}
    (hi : i < a.input.size) (hn : n ≤ 4) : loadAt a s (a.io + w i) n = loadInput a i n := by
  have hio := valid_io hv
  have hj : (a.io + w i).toNat = a.io.toNat + i := by
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  have h8 : (n == 8) = false := by simp; omega
  simp only [loadAt, hj, h8, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [ite_eq_left (by simp; omega), show a.io.toNat + i - a.io.toNat = i by omega]

end NobleByteLev.Native
