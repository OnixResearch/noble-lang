import NobleNativeSrc
import NobleByteLevRegions
import NobleMyersModel
import NobleRegMyersSource

/-!
Tools for the source-level proof of `kernels/search/levenshtein.nssa`
(`NobleRegMyersSource.source`): scratch as the source sees it (`view`), on
which the buffer-level Myers lemmas of `NobleMyersModel` apply, and the
header, input and scratch accesses as source steps. The statement-list and
loop rules are kernel-independent (`NobleNativeSrc`). The call is the
byte-levenshtein/v1 contract (`contract`) as a region-machine call
(`NobleByteLevRegions.toCall`).
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleNative.Refine
open NobleByteLev.Myers
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)
open NobleMemSem (readU64 writeU64)

/-- The byte-levenshtein/v1 contract with `2048 + 40 * m` bytes of scratch and
the smallest frame. The source proof uses only the regions; a build's theorem
assumes its own frame, which implies this one (`valid_frame_mono`). -/
def contract : NobleByteLev.Native.Layout := ⟨[], 0, fun m => 2048 + 40 * m⟩

/-! ### Scratch as the source sees it -/

/-- The source's scratch bytes that have been written, `none` elsewhere. Scratch
starts at heap offset 16, after the header. -/
def view (a : Call) (n : Nat) (mem : SMem) (init : Nat → Bool) : Buf :=
  Array.ofFn (n := n) fun i => if init (16 + i.1) then some (mem (a.base + w i.1)) else none

theorem view_size (a : Call) (n : Nat) (mem : SMem) (init : Nat → Bool) :
    (view a n mem init).size = n := Array.size_ofFn

theorem view_get (a : Call) (n : Nat) (mem : SMem) (init : Nat → Bool) (i : Nat) :
    (view a n mem init)[i]? =
      if i < n then some (if init (16 + i) then some (mem (a.base + w i)) else none) else none := by
  unfold view
  rw [Array.getElem?_ofFn]
  split <;> rfl

theorem loadBytes_bytes : ∀ (n : Nat) (buf : Buf) (i : Nat) (v : W), loadBytes buf i n = some v →
    ∀ k, k < n → ∃ b, buf[i+k]? = some (some b)
  | 0, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n+1, buf, i, v, h, k, hk => by
    simp only [loadBytes] at h
    cases hb : buf[i+n]?.join with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      cases hp : loadBytes buf i n with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
        · exact loadBytes_bytes n buf i p hp k lt
        · cases hg : buf[i+k]? with
          | none => rw [hg] at hb; cases hb
          | some o =>
            rw [hg] at hb
            cases o with
            | none => cases hb
            | some c => exact ⟨c, rfl⟩

/-- An eight-byte source read of written scratch. -/
theorem view_load {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} {init : Nat → Bool}
    {off : Nat} {v : W} (h : loadBytes (view a (L.space a.m) mem init) off 8 = some v) :
    readU64 mem (a.base + w off) = v ∧
      loadFits (toCall (L.space a.m) a) init (a.base + w off) 8 = true := by
  have hb := loadBytes_bytes 8 _ off v h
  have hin : ∀ k, k < 8 → off + k < L.space a.m ∧ init (16 + (off+k)) = true := by
    intro k hk
    obtain ⟨b, hb'⟩ := hb k hk
    rw [view_get] at hb'
    split at hb'
    · rename_i hlt
      refine ⟨hlt, ?_⟩
      cases hi : init (16 + (off+k)) with
      | false => rw [hi] at hb'; cases hb'
      | true => rfl
    · cases hb'
  have hoff : off + 8 ≤ L.space a.m := by have := (hin 7 (by decide)).1; omega
  have hget : ∀ k, k < 8 → (view a (L.space a.m) mem init)[off+k]? =
      some (some (mem (a.base + w off + w k))) := by
    intro k hk
    obtain ⟨hlt, hi⟩ := hin k hk
    rw [view_get]
    simp only [hlt, ↓reduceIte, hi]
    rw [add_w_add]
  have e := loadBytes_eight (f := fun k => mem (a.base + w off + w k)) hget
  rw [h] at e
  cases e
  refine ⟨?_, ?_⟩
  · rw [readU64_bytes]
  · simp only [loadFits, toCall, locate_scr hv (n := 8) (by decide) hoff, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    intro k hk
    left
    rw [show 16 + off + k = 16 + (off + k) by omega]
    exact (hin k hk).2

/-- An eight-byte source write of scratch, marking its bytes written. -/
theorem view_store {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} {init : Nat → Bool}
    {off : Nat} (hoff : off + 8 ≤ L.space a.m) (v : W) :
    view a (L.space a.m) (writeStoreWidth mem (a.base + w off) .u64 v)
        (fun i => init i || (heapOff (toCall (L.space a.m) a) (a.base + w off) 8 ≤ i &&
          i < heapOff (toCall (L.space a.m) a) (a.base + w off) 8 + 8)) =
      writeBytes off v 8 (view a (L.space a.m) mem init) ∧
    storeFits (toCall (L.space a.m) a) (a.base + w off) 8 = true := by
  have hc := valid_ctx hv
  have hb := base_toNat hv (by omega)
  have hloc := locate_scr hv (n := 8) (by decide) hoff
  have hs : heapOff (toCall (L.space a.m) a) (a.base + w off) 8 = 16 + off := by
    simp only [heapOff, toCall, hloc]
  refine ⟨?_, ?_⟩
  · apply Array.ext_getElem?
    intro i
    rw [hs, view_get]
    by_cases hin : off ≤ i ∧ i < off + 8
    · have hk : i - off < 8 := by omega
      have he : i = off + (i - off) := by omega
      rw [he, writeBytes_get_written _ v 8 _ _ hk (by rw [view_size]; exact hoff), ← he]
      have hlt : i < L.space a.m := by omega
      have hm : (16 + off ≤ 16 + i && 16 + i < 16 + off + 8) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hlt, ↓reduceIte, hm, Bool.or_true]
      have hai : a.base + w i = a.base + w off + w (i - off) := by
        rw [add_w_add, ← he]
      rw [hai, store_at (sw' := .u64) rfl mem _ v _ hk]
    · have hold : (writeBytes off v 8 (view a (L.space a.m) mem init))[i]? =
          (view a (L.space a.m) mem init)[i]? := by
        rcases Nat.lt_or_ge i off with h | h
        · exact writeBytes_get_of_lt _ v 8 _ i h
        · exact writeBytes_get_of_le _ v 8 _ i (by omega)
      rw [hold, view_get]
      have hf : (16 + off ≤ 16 + i && 16 + i < 16 + off + 8) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hf, Bool.or_false]
      split
      · rename_i hlt
        have hbi : (a.base + w i).toNat = a.ctx.toNat + 16 + i := by rw [toNat_add_w (by omega), hb]
        rw [store_other (sw' := .u64) rfl mem _ v _ (ne_add_w (by rw [toNat_add_w (by omega), hb]; omega)
          (by rw [hbi, toNat_add_w (by omega), hb]; omega))]
      · rfl
  · simp only [storeFits, toCall, hloc]

/-! ### Slots fixed after the prefix -/

/-- The values the prefix leaves in the argument and constant slots, and the
pointers set before the pattern cases. -/
def fixed (a : Call) : Nat → W
  | 0 => a.ctx | 1 => a.io | 2 => w a.m | 3 => w a.n
  | 4 => 0#64 | 5 => 1#64 | 6 => 2#64 | 7 => 3#64 | 8 => 4#64 | 9 => 6#64 | 10 => 8#64
  | 11 => 11#64 | 12 => 16#64 | 13 => 24#64 | 14 => 63#64 | 15 => 48#64 | 16 => 64#64
  | 17 => 1073741823#64 | 18 => 0xffffffffffffffff#64
  | 26 => a.xptr | 27 => a.yptr | 28 => a.base
  | _ => 0#64

def consts : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

def ptrs : List Nat := consts ++ [26, 27, 28]

/-- The slots in `ks` hold their fixed values. -/
def Fixed (a : Call) (ks : List Nat) (env : SEnv) : Prop := ∀ k ∈ ks, env k = fixed a k

theorem Fixed.upd {a : Call} {ks : List Nat} {env : SEnv} (h : Fixed a ks env) {k : Nat}
    (hk : ks.contains k = false) (v : W) : Fixed a ks (X86_64CallLinkSem.updateSlot env k v) := by
  intro j hj
  have hne : (j == k) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he; subst he
    simp at hk
    exact hk hj
  rw [upd_apply, hne]
  exact h j hj

theorem Fixed.get {a : Call} {ks : List Nat} {env : SEnv} (h : Fixed a ks env) {k : Nat}
    (hk : ks.contains k = true) : env k = fixed a k := h k (List.contains_iff_mem.mp hk)

/-! ### Header and input reads -/

theorem ld_hdr0 {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} (hm : LevMem a mem)
    (g : Gh) :
    readLoadWidth mem (a.ctx + 0#64) .u64 = w a.xo ∧
      (g.load (toCall (L.space a.m) a) .ram (a.ctx + 0#64) (LoadWidth.byteWidth .u64)).ok = g.ok := by
  refine ⟨by rw [BitVec.add_zero]; exact hm.1, ?_⟩
  have hloc := locate_hdr hv (k := 0) (n := 8) (by decide) (by decide)
  rw [show a.ctx + w 0 = a.ctx by simp [w]] at hloc
  have hf : loadFits (toCall (L.space a.m) a) g.init a.ctx 8 = true := by
    simp only [loadFits, toCall, hloc, List.all_eq_true, List.mem_range, Bool.or_eq_true]
    intro k hk; right; simp [heap0_hdr _ a hk]
  simp [Gh.load, hf]

theorem ld_hdr8 {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} (hm : LevMem a mem)
    (g : Gh) :
    readLoadWidth mem (a.ctx + 8#64) .u64 = w a.yo ∧
      (g.load (toCall (L.space a.m) a) .ram (a.ctx + 8#64) (LoadWidth.byteWidth .u64)).ok = g.ok := by
  refine ⟨hm.2.1, ?_⟩
  have hloc := locate_hdr hv (k := 8) (n := 8) (by decide) (by decide)
  have hf : loadFits (toCall (L.space a.m) a) g.init (a.ctx + 8#64) 8 = true := by
    simp only [loadFits, toCall, show a.ctx + 8#64 = a.ctx + w 8 from rfl, hloc, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    intro k hk; right; simp [heap0_hdr8 _ a hk]
  simp [Gh.load, hf]

/-- A pattern or text byte. -/
theorem ld_byte {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} (hm : LevMem a mem)
    (g : Gh) {i : Nat} (hi : i < a.input.size) :
    readLoadWidth mem (a.io + w i) .u8 = byteW a.input[i] ∧
      (g.load (toCall (L.space a.m) a) .ram (a.io + w i) (LoadWidth.byteWidth .u8)).ok = g.ok := by
  refine ⟨?_, ?_⟩
  · simp only [readLoadWidth, NobleMemSem.readU8Bv, hm.2.2 i hi, byteW, BitVec.zeroExtend]
  · have hf : loadFits (toCall (L.space a.m) a) g.init (a.io + w i) 1 = true := by
      simp only [loadFits, toCall, locate_inp hv hi, List.all_eq_true, List.mem_range, Bool.or_eq_true]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      right; simp [heap0_inp _ a hi]
    simp [Gh.load, hf]

theorem xptr_byte {L : Layout} {a : Call} (hv : valid L a = true) {i : Nat} {c : UInt8}
    (hc : a.x[i]? = some c) : a.xptr + w i = a.io + w (a.xo + i) ∧ a.xo + i < a.input.size ∧
      a.input[a.xo + i]? = some c := by
  obtain ⟨hi, hin⟩ := x_get hc
  have hm := valid_xmem hv
  exact ⟨by rw [Call.xptr, add_w_add], by omega, hin⟩

theorem yptr_byte {L : Layout} {a : Call} (hv : valid L a = true) {i : Nat} {c : UInt8}
    (hc : a.y[i]? = some c) : a.yptr + w i = a.io + w (a.yo + i) ∧ a.yo + i < a.input.size ∧
      a.input[a.yo + i]? = some c := by
  obtain ⟨hi, hin⟩ := y_get hc
  have hm := valid_ymem hv
  exact ⟨by rw [Call.yptr, add_w_add], by omega, hin⟩

/-! ### Scratch loads and stores as source steps -/

/-- A source load of an eight-byte scratch word that has been written. -/
theorem ld_step {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} {g : Gh} {off : Nat}
    {v : W} (h : loadBytes (view a (L.space a.m) mem g.init) off 8 = some v) :
    readLoadWidth mem (a.base + w off) .u64 = v ∧
      (g.load (toCall (L.space a.m) a) .ram (a.base + w off) (LoadWidth.byteWidth .u64)).ok = g.ok := by
  obtain ⟨h1, h2⟩ := view_load hv h
  refine ⟨h1, ?_⟩
  simp [Gh.load, h2]

/-- A source store of an eight-byte scratch word. -/
theorem st_step {L : Layout} {a : Call} (hv : valid L a = true) {mem : SMem} {g : Gh} {off : Nat}
    (hoff : off + 8 ≤ L.space a.m) (v : W) (hm : LevMem a mem) :
    view a (L.space a.m) (writeStoreWidth mem (a.base + w off) .u64 v)
        (g.store (toCall (L.space a.m) a) .ram (a.base + w off) (StoreWidth.byteWidth .u64)).init =
      writeBytes off v 8 (view a (L.space a.m) mem g.init) ∧
    (g.store (toCall (L.space a.m) a) .ram (a.base + w off) (StoreWidth.byteWidth .u64)).ok = g.ok ∧
    LevMem a (writeStoreWidth mem (a.base + w off) .u64 v) := by
  have hc := valid_ctx hv
  obtain ⟨h1, h2⟩ := view_store (init := g.init) hv (mem := mem) hoff v
  refine ⟨h1, by simp [Gh.store, h2], LevMem.frame hv hm fun q hq => ?_⟩
  have ha : (a.base + w off).toNat = a.ctx.toNat + 16 + off := by
    rw [toNat_add_w (by rw [base_toNat hv (by omega)]; omega), base_toNat hv (by omega)]
  exact store_other (sw' := .u64) rfl mem _ v q (ne_add_w (by omega) (by rw [ha]; omega))

end NobleByteLev.Myers.Reg
