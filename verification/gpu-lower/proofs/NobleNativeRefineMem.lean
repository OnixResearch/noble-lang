import NobleNativeRefineSound

/-!
Source memory against the native heap for `NobleNativeRefine.validate`: a
heap access the source makes inside the call's regions reads or writes the
same bytes natively.
-/
set_option autoImplicit false
namespace NobleNative.Refine
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative
open NobleMemSem (readU64 readU8Bv writeU64 writeU8Bv writeU8)
open X86_64CallLinkSem (readLoadWidth LoadWidth)
open X86_64StoreWorldSem (writeStoreWidth StoreWidth)

abbrev SMem := NobleMemSem.Mem

/-- The source memory holds the caller's initialized bytes at their addresses. -/
def CallMem (a : Call) (mem : SMem) : Prop :=
  ∀ j o wr b, locate a.regions 0 j 1 = some (o, wr) → a.heap0[o]? = some (some b) → mem (w j) = b

/-- The native heap holds, for each held byte, the source byte at its
address; it holds exactly the bytes the caller initialized or `init` marks
written. -/
structure MemRel (a : Call) (init : Nat → Bool) (mem : SMem) (heap : Buf) : Prop where
  bytes : ∀ j o wr b, locate a.regions 0 j 1 = some (o, wr) → heap[o]? = some (some b) → mem (w j) = b
  init : ∀ i, i < heap.size → (heap[i]?.join.isSome = (init i || (a.heap0[i]?.join).isSome))

theorem CallMem.rel {a : Call} {mem : SMem} (h : CallMem a mem) : MemRel a (fun _ => false) mem a.heap0 :=
  ⟨h, fun _ _ => by simp⟩

/-- The source memory a call presents: each initialized region byte at its
address, zero elsewhere. -/
def memOf (a : Call) : SMem := fun p =>
  match locate a.regions 0 p.toNat 1 with
  | some (o, _) => (a.heap0[o]?.join).getD 0
  | none => 0

theorem memOf_callMem {L : Layout} {a : Call} (hv : valid L a = true) : CallMem a (memOf a) := by
  intro j o wr b hj hb
  have hj1 := locate_fit a.regions 0 j 1 o wr (valid_fit hv) hj
  simp only [memOf, w_toNat j (by omega), hj, hb, Option.join_some, Option.getD_some]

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

/-- A source load of held bytes inside one region reads the same value natively. -/
theorem loadAt_src {L : Layout} {a : Call} (hv : valid L a = true) {s : Cpu} {init : Nat → Bool}
    {mem : SMem} (hsz : s.heap.size = total a.regions) (hm : MemRel a init mem s.heap)
    {addr : W} {lw' : LoadWidth} {n : Nat} (hn : lw lw' = some n)
    (hf : loadFits a init addr n = true) :
    loadAt a s addr n = some (readLoadWidth mem addr lw') := by
  unfold loadFits at hf
  split at hf
  · rename_i o wr hloc
    rw [loadAt_eq hloc]
    simp only [List.all_eq_true, List.mem_range] at hf
    have hr := locate_range a.regions 0 addr.toNat n o wr hloc
    have hbyte : ∀ k, k < n → s.heap[o+k]? = some (some (mem (addr + w k))) := by
      intro k hk
      have hin := hm.init (o+k) (by omega)
      rw [hf k hk] at hin
      have hsub := locate_sub a.regions 0 addr.toNat n o wr k (valid_disjoint hv) hloc hk
      cases hget : s.heap[o+k]? with
      | none => rw [hget] at hin; cases hin
      | some x =>
        cases x with
        | none => rw [hget] at hin; cases hin
        | some b => rw [← w_add, hm.bytes _ _ _ b hsub hget]
    have hn1 : n = 1 ∨ n = 8 := by cases lw' <;> simp [lw] at hn <;> omega
    rcases hn1 with rfl | rfl
    · cases lw' <;> simp [lw] at hn
      have h0 := hbyte 0 (by decide)
      rw [Nat.add_zero] at h0
      rw [loadBytes_one h0]
      simp [readLoadWidth, BitVec.zeroExtend, w]
    · cases lw' <;> simp [lw] at hn
      rw [loadBytes_eight (f := fun k => mem (addr + w k)) hbyte]
      rw [readLoadWidth, readU64_bytes]
  · cases hf

/-! ### Stores -/

theorem storeFits_locate {a : Call} {addr : W} {n : Nat} (hf : storeFits a addr n = true) :
    locate a.regions 0 addr.toNat n = some (heapOff a addr n, true) := by
  unfold storeFits at hf
  unfold heapOff
  split at hf
  · rename_i o wr hloc
    subst hf
    rw [hloc]
  · cases hf

theorem storeAt_src {a : Call} {s : Cpu} {addr : W} {n : Nat} (hf : storeFits a addr n = true)
    (v : W) : storeAt a s addr v n = {s with heap := writeBytes (heapOff a addr n) v n s.heap} :=
  storeAt_eq (storeFits_locate hf) v

/-- A source store inside a writable region and the native write of the same
bytes keep the relation; the written bytes become held. -/
theorem MemRel.store {L : Layout} {a : Call} (hv : valid L a = true) {init : Nat → Bool}
    {mem : SMem} {scr : Buf} (hsz : scr.size = total a.regions) (hm : MemRel a init mem scr)
    {addr : W} {sw' : StoreWidth} {n : Nat} (hn : sw sw' = some n)
    (hf : storeFits a addr n = true) (v : W) :
    MemRel a (fun i => init i || (heapOff a addr n ≤ i && i < heapOff a addr n + n))
      (writeStoreWidth mem addr sw' v) (writeBytes (heapOff a addr n) v n scr) := by
  have hloc := storeFits_locate hf
  generalize heapOff a addr n = o at hloc ⊢
  have hr := locate_range a.regions 0 addr.toNat n o true hloc
  have hfit := locate_fit a.regions 0 addr.toNat n o true (valid_fit hv) hloc
  refine ⟨?_, ?_⟩
  · intro j o' wr' b hj hb
    by_cases hin : o ≤ o' ∧ o' < o + n
    · have hk : o' - o < n := by omega
      have hsub := locate_sub a.regions 0 addr.toNat n o true (o' - o) (valid_disjoint hv) hloc hk
      rw [show o + (o' - o) = o' by omega] at hsub
      have hjj := locate_inj a.regions 0 j _ o' wr' true hj hsub
      rw [show o' = o + (o' - o) by omega, writeBytes_get_written _ v n scr _ hk (by omega)] at hb
      cases hb
      rw [hjj, w_add, store_at hn mem addr v _ hk]
    · have hold : (writeBytes o v n scr)[o']? = scr[o']? := by
        rcases Nat.lt_or_ge o' o with h | h
        · exact writeBytes_get_of_lt _ v n scr o' h
        · exact writeBytes_get_of_le _ v n scr o' (by omega)
      rw [hold] at hb
      rw [store_other hn mem addr v _ ?_]
      · exact hm.bytes j o' wr' b hj hb
      intro k hk he
      have hj1 := locate_fit a.regions 0 j 1 o' wr' (valid_fit hv) hj
      have := congrArg BitVec.toNat he
      rw [w_toNat j (by omega), toNat_add_w (by omega)] at this
      subst this
      have hsub := locate_sub a.regions 0 addr.toNat n o true k (valid_disjoint hv) hloc hk
      rw [hj] at hsub
      simp only [Option.some.injEq, Prod.mk.injEq] at hsub
      omega
  · intro i hi
    rw [writeBytes_size] at hi
    by_cases hin : o ≤ i ∧ i < o + n
    · have hk : i - o < n := by omega
      have he : i = o + (i - o) := by omega
      rw [he, writeBytes_get_written _ v n scr _ hk (by omega), ← he]
      simp [hin.1, hin.2]
    · have hold : (writeBytes o v n scr)[i]? = scr[i]? := by
        rcases Nat.lt_or_ge i o with h | h
        · exact writeBytes_get_of_lt _ v n scr i h
        · exact writeBytes_get_of_le _ v n scr i (by omega)
      rw [hold, hm.init i hi]
      have : (o ≤ i && i < o + n) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [this, Bool.or_false]

end NobleNative.Refine
