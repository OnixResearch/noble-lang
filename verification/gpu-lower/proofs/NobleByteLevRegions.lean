import NobleNativeRefineMem

/-!
The byte-levenshtein/v1 call (`NobleNativeMachine.Call`) as a
`NobleRegionMachine` call. Its heap holds the header (the two input offsets,
little-endian, read-only), then `space` bytes of scratch (writable, not yet
written), then the input (read-only). `toCall_valid` carries the contract's
validity over, `memOf_lev` gives a source proof the header and input it
reads, and the `locate_*` and `heap0_*` facts place each access.
-/
set_option autoImplicit false
namespace NobleByteLev.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open NobleMemSem (readU64)
open NobleNative.Refine (SMem memOf toNat_add_w loadBytes_eight readU64_bytes)

/-- A word as eight little-endian bytes. -/
def leBytes (v : W) : List (Option UInt8) :=
  (List.range 8).map fun k => some ((v >>> (8*k)).toNat.toUInt8)

/-- The header, then `space` bytes of scratch, then the input. -/
def regions (space : Nat) (a : Call) : List NobleNative.Region :=
  [⟨a.ctx, 16, false⟩, ⟨a.base, space, true⟩, ⟨a.io, a.input.size, false⟩]

def heap0 (space : Nat) (a : Call) : Buf :=
  (leBytes (w a.xo) ++ leBytes (w a.yo)).toArray ++ Array.replicate space none ++ a.input.map some

def toCall (space : Nat) (a : Call) : NobleNative.Call :=
  ⟨a.regs, a.stackMem0, regions space a, heap0 space a⟩

/-- The source memory holds the call's header and input. -/
def LevMem (a : Call) (mem : SMem) : Prop :=
  readU64 mem a.ctx = w a.xo ∧ readU64 mem (a.ctx + 8) = w a.yo ∧
  ∀ i (h : i < a.input.size), mem (a.io + w i) = a.input[i]

/-- Memory agreeing outside scratch keeps the header and input. -/
theorem LevMem.frame {L : Layout} {a : Call} (hv : valid L a = true) {mem mem' : SMem}
    (hm : LevMem a mem)
    (hout : ∀ q : W, (q.toNat < a.ctx.toNat + 16 ∨ a.ctx.toNat + 16 + L.space a.m ≤ q.toNat) →
      mem' q = mem q) : LevMem a mem' := by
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
    rw [readU64_bytes, readU64_bytes, hdr p 0 hp (by decide), hdr p 1 hp (by decide),
      hdr p 2 hp (by decide), hdr p 3 hp (by decide), hdr p 4 hp (by decide), hdr p 5 hp (by decide),
      hdr p 6 hp (by decide), hdr p 7 hp (by decide)]
  have h8 : (a.ctx + 8).toNat = a.ctx.toNat + 8 := toNat_add_w (k := 8) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hr a.ctx (by omega)]; exact hm.1
  · rw [hr (a.ctx + 8) (by omega)]; exact hm.2.1
  · intro i hi
    rw [hout (a.io + w i) (by rw [toNat_add_w (by omega)]; omega)]
    exact hm.2.2 i hi

section
variable {L : Layout} {a : Call}

/-- A call valid for a frame is valid for any smaller frame with the same scratch. -/
theorem valid_frame_mono {L' : Layout} (hs : L'.space a.m = L.space a.m) (hf : L'.locals ≤ L.locals)
    (hv : valid L a = true) : valid L' a = true := by
  have h1 : L.frame = 48 + L.locals := rfl
  have h2 : L'.frame = 48 + L'.locals := rfl
  simp only [valid, apart, hs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hv ⊢
  generalize a.sp.toNat = sp at *
  omega

theorem base_toNat (hv : valid L a = true) (hs : 0 < L.space a.m) : a.base.toNat = a.ctx.toNat + 16 := by
  have hc := valid_ctx hv
  simp only [Call.base, BitVec.toNat_add, show (16 : W).toNat = 16 from rfl]
  omega

private theorem valid_parts (hv : valid L a = true) :
    a.ctx.toNat + (16 + L.space a.m) ≤ 2^64 ∧ a.io.toNat + a.input.size ≤ 2^64 ∧
    (a.ctx.toNat + (16 + L.space a.m) ≤ a.io.toNat ∨ a.io.toNat + a.input.size ≤ a.ctx.toNat) ∧
    (a.ctx.toNat + (16 + L.space a.m) ≤ a.sp.toNat - L.frame ∨
      a.sp.toNat - L.frame + (L.frame + 8) ≤ a.ctx.toNat) ∧
    (a.io.toNat + a.input.size ≤ a.sp.toNat - L.frame ∨
      a.sp.toNat - L.frame + (L.frame + 8) ≤ a.io.toNat) ∧
    L.frame ≤ a.sp.toNat ∧ a.sp.toNat % 16 = 8 ∧ a.sp.toNat + 8 < 2^64 := by
  simp only [valid, apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  omega

theorem toCall_valid {L' : NobleNative.Layout} (hf : L'.frame = L.frame) (hv : valid L a = true)
    (hs : 0 < L.space a.m) : NobleNative.valid L' (toCall (L.space a.m) a) = true := by
  have hb := base_toNat hv hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := valid_parts hv
  simp only [NobleNative.valid, toCall, regions, heap0, NobleNative.total, NobleNative.disjoint,
    NobleNative.Call.sp, apart, hf, hb, leBytes, List.all_cons, List.all_nil,
    Array.size_append, List.size_toArray, List.length_append, List.length_map, List.length_range,
    Array.size_replicate, Array.size_map, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.and_true]
  simp only [Call.sp] at h4 h5 h6 h7 h8
  refine ⟨⟨⟨?_, h6⟩, h7⟩, decide_eq_true h8⟩
  generalize (a.regs Gpr.rsp).toNat = sp at *
  generalize L.frame = fr at *
  omega

theorem toCall_sp (space : Nat) (a : Call) : (toCall space a).sp = a.sp := rfl

theorem heap0_hdr (space : Nat) (a : Call) {k : Nat} (hk : k < 8) :
    (heap0 space a)[k]? = some (some ((w a.xo >>> (8*k)).toNat.toUInt8)) := by
  simp [heap0, leBytes, Array.getElem?_append, hk, show k < 16 by omega]

theorem heap0_hdr8 (space : Nat) (a : Call) {k : Nat} (hk : k < 8) :
    (heap0 space a)[8 + k]? = some (some ((w a.yo >>> (8*k)).toNat.toUInt8)) := by
  simp [heap0, leBytes, Array.getElem?_append, show 8 + k < 16 by omega]

theorem heap0_scr (space : Nat) (a : Call) {i : Nat} (hi : i < space) :
    (heap0 space a)[16 + i]? = some none := by
  simp [heap0, leBytes, Array.getElem?_append, hi]

theorem heap0_inp (space : Nat) (a : Call) {i : Nat} (hi : i < a.input.size) :
    (heap0 space a)[16 + space + i]? = some (some a.input[i]) := by
  have h1 : ¬ (16 + space + i < 16) := by omega
  have h2 : ¬ (16 + space + i - 16 < space) := by omega
  have h3 : 16 + space + i - 16 - space = i := by omega
  simp [heap0, leBytes, Array.getElem?_append, h1, h2, h3, hi]

theorem locate_hdr (hv : valid L a = true) {k n : Nat} (hn : 1 ≤ n) (hk : k + n ≤ 16) :
    NobleNative.locate (regions (L.space a.m) a) 0 (a.ctx + w k).toNat n = some (k, false) := by
  obtain ⟨h1, -⟩ := valid_parts hv
  have hj : (a.ctx + w k).toNat = a.ctx.toNat + k := toNat_add_w (by omega)
  have c1 : (decide (a.ctx.toNat ≤ a.ctx.toNat + k) &&
      decide (a.ctx.toNat + k + n ≤ a.ctx.toNat + 16)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [regions, NobleNative.locate, hj, c1, ↓reduceIte]
  simp

theorem locate_scr (hv : valid L a = true) {i n : Nat} (hn : 1 ≤ n) (hi : i + n ≤ L.space a.m) :
    NobleNative.locate (regions (L.space a.m) a) 0 (a.base + w i).toNat n = some (16 + i, true) := by
  obtain ⟨h1, -⟩ := valid_parts hv
  have hb := base_toNat hv (by omega)
  have hj : (a.base + w i).toNat = a.ctx.toNat + 16 + i := by
    rw [toNat_add_w (by omega), hb]
  have c1 : (decide (a.ctx.toNat ≤ a.ctx.toNat + 16 + i) &&
      decide (a.ctx.toNat + 16 + i + n ≤ a.ctx.toNat + 16)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (decide (a.ctx.toNat + 16 ≤ a.ctx.toNat + 16 + i) &&
      decide (a.ctx.toNat + 16 + i + n ≤ a.ctx.toNat + 16 + L.space a.m)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [regions, NobleNative.locate, hj, hb, c1, c2, Bool.false_eq_true, ↓reduceIte]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem locate_inp (hv : valid L a = true) {i : Nat} (hi : i < a.input.size) :
    NobleNative.locate (regions (L.space a.m) a) 0 (a.io + w i).toNat 1 =
      some (16 + L.space a.m + i, false) := by
  obtain ⟨h1, h2, h3, -⟩ := valid_parts hv
  have hj : (a.io + w i).toNat = a.io.toNat + i := toNat_add_w (by omega)
  have c1 : (decide (a.ctx.toNat ≤ a.io.toNat + i) &&
      decide (a.io.toNat + i + 1 ≤ a.ctx.toNat + 16)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (decide (a.base.toNat ≤ a.io.toNat + i) &&
      decide (a.io.toNat + i + 1 ≤ a.base.toNat + L.space a.m)) = false := by
    rcases Nat.eq_zero_or_pos (L.space a.m) with hz | hz
    · simp only [hz, Nat.add_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    · rw [base_toNat hv hz]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c3 : (decide (a.io.toNat ≤ a.io.toNat + i) &&
      decide (a.io.toNat + i + 1 ≤ a.io.toNat + a.input.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [regions, NobleNative.locate, hj, c1, c2, c3, Bool.false_eq_true, ↓reduceIte]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  omega

end

/-- Eight bytes at `p` that spell `v` little-endian read back as `v`. -/
theorem readU64_of_bytes {mem : SMem} {p v : W}
    (h : ∀ k, k < 8 → mem (p + w k) = (v >>> (8*k)).toNat.toUInt8) : readU64 mem p = v := by
  have hb : ∀ k, k < 8 → (writeBytes 0 v 8 (Array.replicate 8 none))[0+k]? =
      some (some (mem (p + w k))) := by
    intro k hk
    rw [writeBytes_get_written 0 v 8 _ k hk (by simp), h k hk]
  have e1 := loadBytes_eight (f := fun k => mem (p + w k)) hb
  rw [roundtrip8 0 v _ (by simp)] at e1
  rw [readU64_bytes]
  exact (Option.some.inj e1).symm

theorem memOf_lev {L : Layout} {a : Call} (hv : valid L a = true) :
    LevMem a (memOf (toCall (L.space a.m) a)) := by
  obtain ⟨h1, -⟩ := valid_parts hv
  have hbyte : ∀ (k : Nat) (b : UInt8), k < 16 → (heap0 (L.space a.m) a)[k]? = some (some b) →
      memOf (toCall (L.space a.m) a) (a.ctx + w k) = b := by
    intro k b hk hget
    simp only [memOf, toCall, locate_hdr hv (k := k) (n := 1) (by omega) (by omega), hget,
      Option.join_some, Option.getD_some]
  refine ⟨?_, ?_, ?_⟩
  · apply readU64_of_bytes
    intro k hk
    rw [hbyte k _ (by omega) (heap0_hdr _ a hk)]
  · apply readU64_of_bytes
    intro k hk
    rw [show a.ctx + 8 = a.ctx + w 8 from rfl, NobleNative.Refine.add_w_add,
      hbyte (8 + k) _ (by omega) (heap0_hdr8 _ a hk)]
  · intro i hi
    simp only [memOf, toCall, locate_inp hv hi, heap0_inp _ a hi, Option.join_some, Option.getD_some]

end NobleByteLev.Native
