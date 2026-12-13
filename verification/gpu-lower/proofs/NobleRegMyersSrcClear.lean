import NobleRegMyersSrcEdges

/-!
The source program clears the equality table before the masks: only the
words of pattern and text letters for short texts (loops 1 and 2), every
word otherwise (loop 3).
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleNative.Refine
open NobleByteLev.Myers NobleByteLev
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-- The fixed slots, the word count and the top bit position. -/
def kept : List Nat := ptrs ++ [36, 38]

/-- Facts every region after the word count keeps. -/
structure Base (a : Call) (env : SEnv) (mw : World) (g : Gh) : Prop where
  fix : Fixed a ptrs env
  mem : LevMem a mw.mem
  ok : g.ok = true
  two : 2 ≤ a.m
  ws : env 36 = w (words a)
  top : env 38 = w ((a.m - 1) % 64)

theorem Base.upd {a : Call} {env : SEnv} {mw : World} {g : Gh} (h : Base a env mw g) {k : Nat}
    (hk : kept.contains k = false) (v : W) : Base a (X86_64CallLinkSem.updateSlot env k v) mw g := by
  have h1 : ptrs.contains k = false := by
    simp only [kept, List.contains_append, Bool.or_eq_false_iff] at hk; exact hk.1
  have h36 : (36 == k) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e; subst e; exact absurd hk (by decide)
  have h38 : (38 == k) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e; subst e; exact absurd hk (by decide)
  exact ⟨h.fix.upd h1 v, h.mem, h.ok, h.two, by rw [upd_apply, h36]; exact h.ws,
    by rw [upd_apply, h38]; exact h.top⟩

/-- After the clear: the table words that are later read are zero. -/
structure SCleared (a : Call) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  zero : ∀ (b : UInt8) (k : Nat), k < words a → (48 ≤ a.n ∨ b ∈ a.x ∨ b ∈ a.y) →
    loadBytes (view a (contract.space a.m) mw.mem g.init) (8 * (b.toNat * words a + k)) 8 = some 0

theorem byte_shl3 (c : UInt8) : byteW c <<< 3 = w (8 * c.toNat) := by
  have := byte_off c
  simp only [evalShiftOp] at this
  exact this

theorem w_succ_bv (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k+1) := w_succ k

/-! ### Pattern letters: loop 1 -/

structure Px (a : Call) (i : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  ctr : env 40 = BitVec.ofNat 64 i
  zero : ∀ b, b ∈ a.x.take i → loadBytes (view a (contract.space a.m) mw.mem g.init) (8 * b.toNat) 8 = some 0

theorem px_step {a : Call} (hv : valid contract a = true) {i : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hi : i < a.m) (h : Px a i env mw g) :
    let r := stepG (evalG (toCall (contract.space a.m) a) loop1) 40 (BitVec.ofNat 64 i) env mw g
    r.2.2.1 = .cont ∧ Px a (i+1) r.1 r.2.1 r.2.2.2 := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ha, hin, hgc⟩ := xptr_byte hv hc
  obtain ⟨hld, hok⟩ := ld_byte (L := contract) hv h.mem g hin
  have hget : a.input[a.xo + i] = c := by
    rw [Array.getElem?_eq_getElem hin] at hgc
    exact Option.some.inj hgc
  have h26 : env 26 = a.xptr := h.fix.get (k := 26) (by decide)
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h4 : env 4 = 0#64 := h.fix.get (k := 4) (by decide)
  have h7 : env 7 = 3#64 := h.fix.get (k := 7) (by decide)
  have hsz : 8 * c.toNat + 8 ≤ contract.space a.m := fits_byte c a.m
  have hb : evalG (toCall (contract.space a.m) a) loop1 env mw g =
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 41 (byteW c)) 42 (w (8 * c.toNat)),
        {mem := writeStoreWidth mw.mem (a.base + w (8 * c.toNat)) .u64 0#64}, .cont,
        (g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.xo + i)) (LoadWidth.byteWidth .u8)).store (toCall (contract.space a.m) a)
          .ram (a.base + w (8 * c.toNat)) (StoreWidth.byteWidth .u64)) := by
    rw [← evalListG_single]
    unfold loop1
    run_src
    simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h26, h28, h4,
      h7, h.ctr, ha, hld, hget]
    simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, byte_shl3]
  intro r
  have hr : r = (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env
        41 (byteW c)) 42 (w (8 * c.toNat))) 40 (BitVec.ofNat 64 i + 1#64),
      {mem := writeStoreWidth mw.mem (a.base + w (8 * c.toNat)) .u64 0#64}, .cont,
      (g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.xo + i)) (LoadWidth.byteWidth .u8)).store (toCall (contract.space a.m) a)
        .ram (a.base + w (8 * c.toNat)) (StoreWidth.byteWidth .u64)) := by
    simp only [r, stepG, hb]
  rw [hr]
  obtain ⟨hview, hsok, hmem⟩ := st_step (g := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.xo + i))
    (LoadWidth.byteWidth .u8)) hv hsz 0#64 h.mem
  refine ⟨rfl, ⟨⟨((h.fix.upd (k := 41) rfl _).upd (k := 42) rfl _).upd (k := 40) rfl _, hmem,
    by rw [hsok, hok, h.ok], h.two, ?_, ?_⟩, ?_, ?_⟩⟩
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.ws
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.top
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · intro b mem
    simp only [hview]
    apply zero_word _ _ (by rw [view_size]; exact hsz)
    intro ne
    rw [List.take_add_one, List.mem_append] at mem
    rcases mem with old | last
    · exact h.zero b old
    · rw [hc] at last; simp at last; exact absurd last ne

/-! ### Text letters: loop 2 -/

structure Py (a : Call) (j : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  ctr : env 43 = BitVec.ofNat 64 j
  zero : ∀ b, (b ∈ a.x ∨ b ∈ a.y.take j) →
    loadBytes (view a (contract.space a.m) mw.mem g.init) (8 * b.toNat) 8 = some 0

theorem py_step {a : Call} (hv : valid contract a = true) {j : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hj : j < a.n) (h : Py a j env mw g) :
    let r := stepG (evalG (toCall (contract.space a.m) a) loop2) 43 (BitVec.ofNat 64 j) env mw g
    r.2.2.1 = .cont ∧ Py a (j+1) r.1 r.2.1 r.2.2.2 := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  obtain ⟨c, hc⟩ : ∃ c, a.y[j]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ha, hin, hgc⟩ := yptr_byte hv hc
  obtain ⟨hld, hok⟩ := ld_byte (L := contract) hv h.mem g hin
  have hget : a.input[a.yo + j] = c := by
    rw [Array.getElem?_eq_getElem hin] at hgc
    exact Option.some.inj hgc
  have h27 : env 27 = a.yptr := h.fix.get (k := 27) (by decide)
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h4 : env 4 = 0#64 := h.fix.get (k := 4) (by decide)
  have h7 : env 7 = 3#64 := h.fix.get (k := 7) (by decide)
  have hsz : 8 * c.toNat + 8 ≤ contract.space a.m := fits_byte c a.m
  have hb : evalG (toCall (contract.space a.m) a) loop2 env mw g =
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 44 (byteW c)) 45 (w (8 * c.toNat)),
        {mem := writeStoreWidth mw.mem (a.base + w (8 * c.toNat)) .u64 0#64}, .cont,
        (g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.yo + j)) (LoadWidth.byteWidth .u8)).store (toCall (contract.space a.m) a)
          .ram (a.base + w (8 * c.toNat)) (StoreWidth.byteWidth .u64)) := by
    rw [← evalListG_single]
    unfold loop2
    run_src
    simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h27, h28, h4,
      h7, h.ctr, ha, hld, hget]
    simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, byte_shl3]
  intro r
  rw [show r = _ from stepG_cont hb]
  obtain ⟨hview, hsok, hmem⟩ := st_step (g := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.yo + j))
    (LoadWidth.byteWidth .u8)) hv hsz 0#64 h.mem
  refine ⟨rfl, ⟨⟨((h.fix.upd (k := 44) rfl _).upd (k := 45) rfl _).upd (k := 43) rfl _, hmem,
    by rw [hsok, hok, h.ok], h.two, ?_, ?_⟩, ?_, ?_⟩⟩
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.ws
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.top
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · intro b mem
    simp only [hview]
    apply zero_word _ _ (by rw [view_size]; exact hsz)
    intro ne
    rcases mem with inx | iny
    · exact h.zero b (.inl inx)
    · rw [List.take_add_one, List.mem_append] at iny
      rcases iny with old | last
      · exact h.zero b (.inr old)
      · rw [hc] at last; simp at last; exact absurd last ne

/-! ### Every word: loop 3 -/

structure Ln (a : Call) (l : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  k32 : env 46 = 32#64
  k40 : env 47 = 40#64
  k56 : env 48 = 56#64
  ctr : env 50 = BitVec.ofNat 64 l
  zero : ∀ q, q < 8 * l → loadBytes (view a (contract.space a.m) mw.mem g.init) (8 * q) 8 = some 0

theorem line_shl6 {l : Nat} (hl : l < 2^30) : BitVec.ofNat 64 l <<< 6 = w (64 * l) := by
  have := line_off hl
  simp only [evalShiftOp] at this
  exact this

theorem ln_step {a : Call} (hv : valid contract a = true) {l : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hl : l < 32 * words a) (h : Ln a l env mw g) :
    let r := stepG (evalG (toCall (contract.space a.m) a) loop3) 50 (BitVec.ofNat 64 l) env mw g
    r.2.2.1 = .cont ∧ Ln a (l+1) r.1 r.2.1 r.2.2.2 := by
  have hW := words_small hv
  have room : 64 * l + 64 ≤ contract.space a.m := by
    have := h.two
    have hw : words a = (a.m + 63) / 64 := rfl
    show 64 * l + 64 ≤ 2048 + 40 * a.m
    omega
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h4 : env 4 = 0#64 := h.fix.get (k := 4) (by decide)
  have h9 : env 9 = 6#64 := h.fix.get (k := 9) (by decide)
  have h10 : env 10 = 8#64 := h.fix.get (k := 10) (by decide)
  have h12 : env 12 = 16#64 := h.fix.get (k := 12) (by decide)
  have h13 : env 13 = 24#64 := h.fix.get (k := 13) (by decide)
  have h15 : env 15 = 48#64 := h.fix.get (k := 15) (by decide)
  have e : ∀ k : Nat, a.base + w (64 * l) + w k = a.base + w (64 * l + k) := fun k => add_w_add _ _ _
  let g0 := g
  let g1 := g0.store (toCall (contract.space a.m) a) .ram (a.base + w (64 * l)) (StoreWidth.byteWidth .u64)
  let g2 := g1.store (toCall (contract.space a.m) a) .ram (a.base + w (64 * l + 8)) (StoreWidth.byteWidth .u64)
  let g3 := g2.store (toCall (contract.space a.m) a) .ram (a.base + w (64 * l + 16)) (StoreWidth.byteWidth .u64)
  let g4 := g3.store (toCall (contract.space a.m) a) .ram (a.base + w (64 * l + 24)) (StoreWidth.byteWidth .u64)
  let g5 := g4.store (toCall (contract.space a.m) a) .ram (a.base + w (64 * l + 32)) (StoreWidth.byteWidth .u64)
  let g6 := g5.store (toCall (contract.space a.m) a) .ram (a.base + w (64 * l + 40)) (StoreWidth.byteWidth .u64)
  let g7 := g6.store (toCall (contract.space a.m) a) .ram (a.base + w (64 * l + 48)) (StoreWidth.byteWidth .u64)
  let g8 := g7.store (toCall (contract.space a.m) a) .ram (a.base + w (64 * l + 56)) (StoreWidth.byteWidth .u64)
  let m1 := writeStoreWidth mw.mem (a.base + w (64 * l)) .u64 0#64
  let m2 := writeStoreWidth m1 (a.base + w (64 * l + 8)) .u64 0#64
  let m3 := writeStoreWidth m2 (a.base + w (64 * l + 16)) .u64 0#64
  let m4 := writeStoreWidth m3 (a.base + w (64 * l + 24)) .u64 0#64
  let m5 := writeStoreWidth m4 (a.base + w (64 * l + 32)) .u64 0#64
  let m6 := writeStoreWidth m5 (a.base + w (64 * l + 40)) .u64 0#64
  let m7 := writeStoreWidth m6 (a.base + w (64 * l + 48)) .u64 0#64
  let m8 := writeStoreWidth m7 (a.base + w (64 * l + 56)) .u64 0#64
  have hb : evalG (toCall (contract.space a.m) a) loop3 env mw g =
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 51 (w (64 * l))) 52
          (a.base + w (64 * l)), {mem := m8}, .cont, g8) := by
    rw [← evalListG_single]
    unfold loop3
    run_src
    simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h28, h4,
      h9, h10, h12, h13, h15, h.k32, h.k40, h.k56, h.ctr]
    simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      line_shl6 (show l < 2^30 by omega), BitVec.add_zero]
    simp only [show (8#64 : W) = w 8 from rfl, show (16#64 : W) = w 16 from rfl,
      show (24#64 : W) = w 24 from rfl, show (32#64 : W) = w 32 from rfl, show (40#64 : W) = w 40 from rfl,
      show (48#64 : W) = w 48 from rfl, show (56#64 : W) = w 56 from rfl, e]
    rfl
  intro r
  rw [show r = _ from stepG_cont hb]
  obtain ⟨v1, o1, c1⟩ := st_step (g := g0) hv (off := 64 * l) (by omega) 0#64 h.mem
  obtain ⟨v2, o2, c2⟩ := st_step (g := g1) hv (off := 64 * l + 8) (by omega) 0#64 c1
  obtain ⟨v3, o3, c3⟩ := st_step (g := g2) hv (off := 64 * l + 16) (by omega) 0#64 c2
  obtain ⟨v4, o4, c4⟩ := st_step (g := g3) hv (off := 64 * l + 24) (by omega) 0#64 c3
  obtain ⟨v5, o5, c5⟩ := st_step (g := g4) hv (off := 64 * l + 32) (by omega) 0#64 c4
  obtain ⟨v6, o6, c6⟩ := st_step (g := g5) hv (off := 64 * l + 40) (by omega) 0#64 c5
  obtain ⟨v7, o7, c7⟩ := st_step (g := g6) hv (off := 64 * l + 48) (by omega) 0#64 c6
  obtain ⟨v8, o8, c8⟩ := st_step (g := g7) hv (off := 64 * l + 56) (by omega) 0#64 c7
  refine ⟨rfl, ⟨⟨((h.fix.upd (k := 51) rfl _).upd (k := 52) rfl _).upd (k := 50) rfl _, c8,
    o8.trans (o7.trans (o6.trans (o5.trans (o4.trans (o3.trans (o2.trans (o1.trans h.ok))))))),
    h.two, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.ws
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.top
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.k32
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.k40
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.k56
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · intro q hq
    show loadBytes (view a (contract.space a.m) m8 g8.init) (8 * q) 8 = some 0
    rw [v8, v7, v6, v5, v4, v3, v2, v1]
    exact line_zero _ l (by rw [view_size]; exact room) h.zero q hq

/-! ### The two clears -/

theorem branch4_run {a : Call} (hv : valid contract a = true) (small : a.n < 48) {env : SEnv} {mw : World}
    {g : Gh} (h : Base a env mw g) :
    (evalG (toCall (contract.space a.m) a) branch4 env mw g).2.2.1 = .cont ∧
      SCleared a (evalG (toCall (contract.space a.m) a) branch4 env mw g).1
        (evalG (toCall (contract.space a.m) a) branch4 env mw g).2.1 (evalG (toCall (contract.space a.m) a) branch4 env mw g).2.2.2 := by
  obtain ⟨hx, hy, hmn, -⟩ := valid_extent hv
  have hm := m_small hv
  have hn := n_small hv
  rw [← evalListG_single]
  unfold branch4
  run_src
  rw [el_loop, el_loop, el_nil]
  have hN1 : (env 2).toNat = a.m := by rw [h.fix.get (k := 2) (by decide)]; exact toNat_w (by omega)
  have hp := loop_inv (A := toCall (contract.space a.m) a) (cnt := 2) (it := 40) (body := loop1) (env := env)
    (mw := mw) (g := g) (Px a) hN1 (fun k e m g0 hk hp => px_step hv hk hp)
    ⟨h.upd (k := 40) rfl _, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte], by simp⟩
  generalize loopRes (toCall (contract.space a.m) a) 2 40 loop1 env mw g = r1 at hp ⊢
  obtain ⟨e1, w1, g1⟩ := r1
  dsimp only at hp
  have hN2 : (e1 3).toNat = a.n := by rw [hp.fix.get (k := 3) (by decide)]; exact toNat_w (by omega)
  have hq := loop_inv (A := toCall (contract.space a.m) a) (cnt := 3) (it := 43) (body := loop2) (env := e1)
    (mw := w1) (g := g1) (Py a) hN2 (fun k e m g0 hk hp => py_step hv hk hp)
    ⟨hp.upd (k := 43) rfl _, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      fun b mem => by
        rcases mem with inx | iny
        · exact hp.zero b (by rw [List.take_of_length_le (by omega)]; exact inx)
        · simp at iny⟩
  generalize loopRes (toCall (contract.space a.m) a) 3 43 loop2 e1 w1 g1 = r2 at hq ⊢
  obtain ⟨e2, w2, g2⟩ := r2
  dsimp only at hq
  refine ⟨rfl, hq.toBase, ?_⟩
  have w1' : words a = 1 := by have := h.two; unfold words; omega
  intro b k hk which
  rw [w1'] at hk ⊢
  have k0 : k = 0 := by omega
  subst k0
  rw [show 8 * (b.toNat * 1 + 0) = 8 * b.toNat by omega]
  apply hq.zero b
  rcases which with big | inx | iny
  · omega
  · exact .inl inx
  · exact .inr (by rw [List.take_of_length_le (by omega)]; exact iny)

theorem mul32 {W : Nat} (hW : W < 2^30) : w W * 32#64 = w (32 * W) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show W < 2^64 by omega)]
  omega

theorem branch5_run {a : Call} (hv : valid contract a = true) {env : SEnv} {mw : World}
    {g : Gh} (h : Base a env mw g) :
    (evalG (toCall (contract.space a.m) a) branch5 env mw g).2.2.1 = .cont ∧
      SCleared a (evalG (toCall (contract.space a.m) a) branch5 env mw g).1
        (evalG (toCall (contract.space a.m) a) branch5 env mw g).2.1 (evalG (toCall (contract.space a.m) a) branch5 env mw g).2.2.2 := by
  have hW := words_small hv
  rw [← evalListG_single]
  unfold branch5
  run_src
  rw [el_loop, el_nil]
  let e0 := X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
    (X86_64CallLinkSem.updateSlot env 46 32#64) 47 40#64) 48 56#64) 49
      (evalScalarBinOp .mul (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
        (X86_64CallLinkSem.updateSlot env 46 32#64) 47 40#64) 48 56#64 36)
        (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
        (X86_64CallLinkSem.updateSlot env 46 32#64) 47 40#64) 48 56#64 46))
  have hN : (e0 49).toNat = 32 * words a := by
    simp only [e0, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h.ws,
      evalScalarBinOp, mul32 (show words a < 2^30 by omega)]
    exact toNat_w (by omega)
  have hl := loop_inv (A := toCall (contract.space a.m) a) (cnt := 49) (it := 50) (body := loop3) (env := e0)
    (mw := mw) (g := g) (Ln a) hN (fun k e m g0 hk hp => ln_step hv hk hp)
    ⟨((((h.upd (k := 46) rfl _).upd (k := 47) rfl _).upd (k := 48) rfl _).upd (k := 49) rfl _).upd
      (k := 50) rfl _,
      by simp only [e0, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true],
      by simp only [e0, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true],
      by simp only [e0, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true],
      by simp only [upd_apply, beq_self_eq_true, ↓reduceIte], by simp⟩
  generalize loopRes (toCall (contract.space a.m) a) 49 50 loop3 e0 mw g = r at hl ⊢
  obtain ⟨e1, w1, g1⟩ := r
  dsimp only at hl
  refine ⟨rfl, hl.toBase, ?_⟩
  intro b k hk _
  apply hl.zero
  have := b.toNat_lt
  have : b.toNat * words a + k < 256 * words a := by
    have := Nat.mul_le_mul_right (words a) (show b.toNat + 1 ≤ 256 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  omega

end NobleByteLev.Myers.Reg
