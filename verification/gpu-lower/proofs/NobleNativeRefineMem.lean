import NobleNativeRefineSound

/-!
Source memory against native scratch for `NobleNativeRefine.validate`: a heap
access the source makes inside a native region reads or writes the same
bytes natively.
-/
set_option autoImplicit false
namespace NobleByteLev.Native.Refine
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native
open NobleMemSem (readU64 readU8Bv writeU64 writeU8Bv writeU8)
open X86_64CallLinkSem (readLoadWidth LoadWidth)
open X86_64StoreWorldSem (writeStoreWidth StoreWidth)

abbrev SMem := NobleMemSem.Mem

/-- The source memory holds the call's header and input. -/
def CallMem (a : Call) (mem : SMem) : Prop :=
  readU64 mem a.ctx = w a.xo ∧ readU64 mem (a.ctx + 8) = w a.yo ∧
  ∀ i (h : i < a.input.size), mem (a.io + w i) = a.input[i]

/-- Native scratch holds the source bytes it has written, and exactly the
bytes `init` marks are written. -/
structure MemRel (a : Call) (init : Nat → Bool) (mem : SMem) (scr : Buf) : Prop where
  call : CallMem a mem
  bytes : ∀ i b, scr[i]? = some (some b) → mem (a.base + w i) = b
  init : ∀ i, i < scr.size → (scr[i]?.join.isSome = init i)

/-! ### Address arithmetic -/

theorem toNat_add_w {p : W} {k : Nat} (h : p.toNat + k < 2^64) : (p + w k).toNat = p.toNat + k := by
  simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt h]

theorem eq_add_w {p q : W} {k : Nat} (h : p.toNat = q.toNat + k) (hk : q.toNat + k < 2^64) :
    p = q + w k := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_add_w hk, h]

theorem add_w_add (p : W) (i k : Nat) : p + w i + w k = p + w (i + k) := by
  rw [BitVec.add_assoc]; congr 1; simp only [w, BitVec.ofNat_add]

/-- Addresses outside `[p, p+n)` differ from every `p + k`, `k < n`. -/
theorem ne_add_w {p q : W} {n : Nat} (hn : p.toNat + n ≤ 2^64)
    (hq : q.toNat < p.toNat ∨ p.toNat + n ≤ q.toNat) : ∀ k, k < n → q ≠ p + w k := by
  intro k hk he
  have := congrArg BitVec.toNat he
  rw [toNat_add_w (by omega)] at this
  omega

/-! ### Bytes of a stored word -/

theorem byte_eq (v : W) (k : Nat) :
    (v >>> (8*k)).toNat.toUInt8 = UInt8.ofBitVec (BitVec.extractLsb' (8*k) 8 v) := by
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight,
    Nat.toUInt8_eq]
  rfl

theorem writeU64_other (mem : SMem) (p v q : W) (h : ∀ k, k < 8 → q ≠ p + w k) :
    writeU64 mem p v q = mem q := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [w, BitVec.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  simp [writeU64, writeU8Bv, writeU8, h0, h1, h2, h3, h4, h5, h6, h7]

theorem writeU8Bv_other (mem : SMem) (p q : W) (v : BitVec 8) (h : q ≠ p) :
    writeU8Bv mem p v q = mem q := by
  simp [writeU8Bv, writeU8, h]

theorem writeU64_at (mem : SMem) (p v : W) (k : Nat) (hk : k < 8) :
    writeU64 mem p v (p + w k) = UInt8.ofBitVec (BitVec.extractLsb' (8*k) 8 v) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [writeU64, writeU8Bv, writeU8, w, BitVec.add_right_inj]

/-- What a source store of `n` bytes leaves at `p + k`. -/
theorem store_at {sw' : StoreWidth} {n : Nat} (hn : sw sw' = some n) (mem : SMem) (p v : W)
    (k : Nat) (hk : k < n) :
    writeStoreWidth mem p sw' v (p + w k) = (v >>> (8*k)).toNat.toUInt8 := by
  rw [byte_eq]
  cases sw' with
  | u8 =>
    cases hn
    have : k = 0 := by omega
    subst this
    simp [writeStoreWidth, writeU8Bv, writeU8, w]
  | u64 =>
    cases hn
    exact writeU64_at mem p v k hk
  | u16 => cases hn
  | u32 => cases hn

theorem store_other {sw' : StoreWidth} {n : Nat} (hn : sw sw' = some n) (mem : SMem) (p v q : W)
    (h : ∀ k, k < n → q ≠ p + w k) : writeStoreWidth mem p sw' v q = mem q := by
  cases sw' with
  | u8 =>
    cases hn
    have h0 := h 0 (by decide)
    simp only [w, BitVec.add_zero] at h0
    exact writeU8Bv_other mem p q _ h0
  | u64 =>
    cases hn
    exact writeU64_other mem p v q h
  | u16 => cases hn
  | u32 => cases hn

/-! ### Header and input survive scratch stores -/

/-- Memory agreeing outside scratch keeps the header and input. -/
theorem CallMem.frame {L : Layout} {a : Call} (hv : valid L a = true) {mem mem' : SMem}
    (hm : CallMem a mem)
    (hout : ∀ q : W, (q.toNat < a.ctx.toNat + 16 ∨ a.ctx.toNat + 16 + L.space a.m ≤ q.toNat) →
      mem' q = mem q) : CallMem a mem' := by
  have hc := valid_ctx hv
  have hio := valid_io hv
  have hap : a.ctx.toNat + (16 + L.space a.m) ≤ a.io.toNat ∨
      a.io.toNat + a.input.size ≤ a.ctx.toNat := by
    have h := valid_apart hv
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  have hdr : ∀ (p : W) (k : Nat), p.toNat + 8 ≤ a.ctx.toNat + 16 → k < 8 → mem' (p + w k) = mem (p + w k) := by
    intro p k hp hk
    apply hout; left; rw [toNat_add_w (by omega)]; omega
  have hr : ∀ p : W, p.toNat + 8 ≤ a.ctx.toNat + 16 → readU64 mem' p = readU64 mem p := by
    intro p hp
    have e := fun k (hk : k < 8) => hdr p k hp hk
    have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
    have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide)
    have e6 := e 6 (by decide); have e7 := e 7 (by decide)
    simp only [w, BitVec.add_zero] at e0 e1 e2 e3 e4 e5 e6 e7
    simp only [readU64, e0, e1, e2, e3, e4, e5, e6, e7]
  have h8 : (a.ctx + 8).toNat = a.ctx.toNat + 8 := toNat_add_w (k := 8) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hr a.ctx (by omega)]; exact hm.1
  · rw [hr (a.ctx + 8) (by omega)]; exact hm.2.1
  · intro i hi
    rw [hout (a.io + w i) (by rw [toNat_add_w (by omega)]; omega)]
    exact hm.2.2 i hi

/-! ### Loads -/

theorem loadBytes_one {buf : Buf} {i : Nat} {b : UInt8} (h : buf[i]? = some (some b)) :
    loadBytes buf i 1 = some (b.toBitVec.setWidth 64) := by
  simp [loadBytes, h]

theorem loadBytes_eight {buf : Buf} {i : Nat} {f : Nat → UInt8}
    (h : ∀ k, k < 8 → buf[i+k]? = some (some (f k))) :
    loadBytes buf i 8 = some ((f 0).toBitVec.setWidth 64 ||| ((f 1).toBitVec.setWidth 64 <<< 8) |||
      ((f 2).toBitVec.setWidth 64 <<< 16) ||| ((f 3).toBitVec.setWidth 64 <<< 24) |||
      ((f 4).toBitVec.setWidth 64 <<< 32) ||| ((f 5).toBitVec.setWidth 64 <<< 40) |||
      ((f 6).toBitVec.setWidth 64 <<< 48) ||| ((f 7).toBitVec.setWidth 64 <<< 56)) := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [Nat.add_zero] at h0
  simp [loadBytes, h0, h1, h2, h3, h4, h5, h6, h7]

theorem readU64_bytes (mem : SMem) (p : W) :
    readU64 mem p = (mem (p + w 0)).toBitVec.setWidth 64 ||| ((mem (p + w 1)).toBitVec.setWidth 64 <<< 8) |||
      ((mem (p + w 2)).toBitVec.setWidth 64 <<< 16) ||| ((mem (p + w 3)).toBitVec.setWidth 64 <<< 24) |||
      ((mem (p + w 4)).toBitVec.setWidth 64 <<< 32) ||| ((mem (p + w 5)).toBitVec.setWidth 64 <<< 40) |||
      ((mem (p + w 6)).toBitVec.setWidth 64 <<< 48) ||| ((mem (p + w 7)).toBitVec.setWidth 64 <<< 56) := by
  simp [readU64, w, BitVec.shiftLeft_eq', BitVec.zeroExtend]

/-- A source load inside a native region reads the same value natively. -/
theorem loadAt_src {L : Layout} {a : Call} (hv : valid L a = true) {s : Cpu} {init : Nat → Bool}
    {mem : SMem} (hsz : s.scratch.size = L.space a.m) (hm : MemRel a init mem s.scratch)
    {addr : W} {lw' : LoadWidth} {n : Nat} (hn : lw lw' = some n)
    (hf : loadFits a (L.space a.m) init addr n = true) :
    loadAt a s addr n = some (readLoadWidth mem addr lw') := by
  have hc := valid_ctx hv
  have hio := valid_io hv
  have hap : a.ctx.toNat + (16 + L.space a.m) ≤ a.io.toNat ∨
      a.io.toNat + a.input.size ≤ a.ctx.toNat := by
    have h := valid_apart hv
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  have hn1 : n = 1 ∨ n = 8 := by cases lw' <;> simp [lw] at hn <;> omega
  simp only [loadFits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hf
  rcases hf with (⟨hn8, hj | hj⟩ | ⟨⟨hn4, hlo⟩, hhi⟩) | ⟨⟨hlo, hhi⟩, hall⟩
  · -- the first header word
    subst hn8
    have ha : addr = a.ctx := BitVec.eq_of_toNat_eq hj
    subst ha
    cases lw' <;> simp [lw] at hn
    simp only [loadAt, beq_self_eq_true, Bool.and_self, ite_true, readLoadWidth, hm.call.1, w]
  · -- the second header word
    subst hn8
    have ha : addr = a.ctx + w 8 := eq_add_w hj (by omega)
    cases lw' <;> simp [lw] at hn
    have hne : (a.ctx.toNat + 8 = a.ctx.toNat) = False := by simp
    simp only [loadAt, hj, readLoadWidth, beq_iff_eq, Bool.and_eq_true, true_and, hne, ↓reduceIte]
    rw [ha]; exact congrArg some hm.call.2.1.symm
  · -- an input byte
    have h1 : n = 1 := by omega
    subst h1
    cases lw' <;> simp [lw] at hn
    have ha : addr = a.io + w (addr.toNat - a.io.toNat) := eq_add_w (by omega) (by omega)
    have hi : addr.toNat - a.io.toNat < a.input.size := by omega
    rw [ha, readInputN hv s hi (by decide)]
    have hb := hm.call.2.2 _ hi
    simp only [loadInput, Nat.add_zero, Array.getElem?_eq_getElem hi, readLoadWidth, readU8Bv, hb]
    simp [BitVec.zeroExtend]
  · -- initialized scratch
    have hoff : addr.toNat - (a.ctx.toNat + 16) + n ≤ L.space a.m := by omega
    have hn0 : 1 ≤ n := by omega
    have ha : addr = a.base + w (addr.toNat - (a.ctx.toNat + 16)) := by
      apply BitVec.eq_of_toNat_eq
      rw [base_addr hv (by omega)]; omega
    have hbyte : ∀ k, k < n → s.scratch[addr.toNat - (a.ctx.toNat + 16) + k]? =
        some (some (mem (a.base + w (addr.toNat - (a.ctx.toNat + 16) + k)))) := by
      intro k hk
      have hin := hm.init (addr.toNat - (a.ctx.toNat + 16) + k) (by omega)
      rw [hall k hk] at hin
      cases hget : s.scratch[addr.toNat - (a.ctx.toNat + 16) + k]? with
      | none => rw [hget] at hin; cases hin
      | some o =>
        cases o with
        | none => rw [hget] at hin; cases hin
        | some b => rw [hm.bytes _ b hget]
    rw [ha, readScratchN hv s (by omega)]
    rw [← ha]
    rcases hn1 with rfl | rfl
    · cases lw' <;> simp [lw] at hn
      have h0 := hbyte 0 (by decide)
      rw [Nat.add_zero, ← ha] at h0
      rw [loadBytes_one h0]
      simp [readLoadWidth, BitVec.zeroExtend]
    · cases lw' <;> simp [lw] at hn
      rw [loadBytes_eight (f := fun k => mem (addr + w k)) (fun k hk => by
        rw [hbyte k hk, ← add_w_add, ← ha])]
      rw [readLoadWidth, readU64_bytes]

/-! ### Stores -/

theorem storeAt_src {L : Layout} {a : Call} (hv : valid L a = true) {s : Cpu}
    (hsz : s.scratch.size = L.space a.m) {addr : W} {n : Nat} (hn : 1 ≤ n)
    (hf : storeFits a (L.space a.m) addr n = true) (v : W) :
    storeAt a s addr v n = {s with scratch := writeBytes (addr.toNat - (a.ctx.toNat + 16)) v n s.scratch} := by
  have hc := valid_ctx hv
  simp only [storeFits, Bool.and_eq_true, decide_eq_true_eq] at hf
  have ha : addr = a.base + w (addr.toNat - (a.ctx.toNat + 16)) := by
    apply BitVec.eq_of_toNat_eq
    rw [base_addr hv (by omega)]; omega
  conv => lhs; rw [ha]
  exact storeScratchN hv s hsz _ v n hn (by omega)

/-- A source store inside scratch and the native write of the same bytes keep
the relation; the written bytes become initialized. -/
theorem MemRel.store {L : Layout} {a : Call} (hv : valid L a = true) {init : Nat → Bool}
    {mem : SMem} {scr : Buf} (hsz : scr.size = L.space a.m) (hm : MemRel a init mem scr)
    {addr : W} {sw' : StoreWidth} {n : Nat} (hn : sw sw' = some n)
    (hf : storeFits a (L.space a.m) addr n = true) (v : W) :
    MemRel a (fun i => init i ||
        (addr.toNat - (a.ctx.toNat + 16) ≤ i && i < addr.toNat - (a.ctx.toNat + 16) + n))
      (writeStoreWidth mem addr sw' v) (writeBytes (addr.toNat - (a.ctx.toNat + 16)) v n scr) := by
  have hc := valid_ctx hv
  have hn1 : 1 ≤ n := by cases sw' <;> simp [sw] at hn <;> omega
  simp only [storeFits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hlo, hhi⟩ := hf
  have hout : ∀ q : W, (q.toNat < a.ctx.toNat + 16 ∨ a.ctx.toNat + 16 + L.space a.m ≤ q.toNat) →
      writeStoreWidth mem addr sw' v q = mem q := fun q hq =>
    store_other hn mem addr v q (ne_add_w (by omega) (by omega))
  refine ⟨CallMem.frame hv hm.call hout, ?_, ?_⟩
  · intro i b hb
    by_cases hin : addr.toNat - (a.ctx.toNat + 16) ≤ i ∧ i < addr.toNat - (a.ctx.toNat + 16) + n
    · have hk : i - (addr.toNat - (a.ctx.toNat + 16)) < n := by omega
      have hi : i = addr.toNat - (a.ctx.toNat + 16) + (i - (addr.toNat - (a.ctx.toNat + 16))) := by
        omega
      rw [hi, writeBytes_get_written _ v n scr _ hk (by omega)] at hb
      cases hb
      have ha : a.base + w i = addr + w (i - (addr.toNat - (a.ctx.toNat + 16))) := by
        apply BitVec.eq_of_toNat_eq
        rw [base_addr hv (by omega), toNat_add_w (by omega)]; omega
      rw [ha, store_at hn mem addr v _ hk]
    · have hold : (writeBytes (addr.toNat - (a.ctx.toNat + 16)) v n scr)[i]? = scr[i]? := by
        rcases Nat.lt_or_ge i (addr.toNat - (a.ctx.toNat + 16)) with h | h
        · exact writeBytes_get_of_lt _ v n scr i h
        · exact writeBytes_get_of_le _ v n scr i (by omega)
      rw [hold] at hb
      have hi : i < scr.size := by
        rcases Nat.lt_or_ge i scr.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hb; cases hb
      rw [store_other hn mem addr v _ (ne_add_w (by omega) (by rw [base_addr hv (by omega)]; omega))]
      exact hm.bytes i b hb
  · intro i hi
    rw [writeBytes_size] at hi
    by_cases hin : addr.toNat - (a.ctx.toNat + 16) ≤ i ∧ i < addr.toNat - (a.ctx.toNat + 16) + n
    · have hk : i - (addr.toNat - (a.ctx.toNat + 16)) < n := by omega
      have he : i = addr.toNat - (a.ctx.toNat + 16) + (i - (addr.toNat - (a.ctx.toNat + 16))) := by
        omega
      rw [he, writeBytes_get_written _ v n scr _ hk (by omega), ← he]
      simp [hin.1, hin.2]
    · have hold : (writeBytes (addr.toNat - (a.ctx.toNat + 16)) v n scr)[i]? = scr[i]? := by
        rcases Nat.lt_or_ge i (addr.toNat - (a.ctx.toNat + 16)) with h | h
        · exact writeBytes_get_of_lt _ v n scr i h
        · exact writeBytes_get_of_le _ v n scr i (by omega)
      rw [hold, hm.init i hi]
      have : (addr.toNat - (a.ctx.toNat + 16) ≤ i && i < addr.toNat - (a.ctx.toNat + 16) + n) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [this, Bool.or_false]

end NobleByteLev.Native.Refine
