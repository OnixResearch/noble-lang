import NobleRegMyersSrcSingle

/-!
Two or more pattern words in the source program: the multiword masks
(loop 6) and the initial planes after the table (loop 7).
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleNative.Refine
open NobleByteLev.Myers NobleByteLev
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

theorem shr6 {p : Nat} (hp : p < 2^64) : w p >>> 6 = w (p / 64) := by
  have := shr_w 6 (by decide) hp
  simp only [evalShiftOp] at this
  exact this

theorem and63 {n : Nat} (hn : n < 2^64) : w n &&& 0x3f#64 = w (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, toNat_w hn]
  rw [show (0x3f#64 : W).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_w (by omega)]

theorem one_shl_mod (p : Nat) : 1#64 <<< ((w (p % 64)).toNat % 64) = 1#64 <<< (p % 64) := by
  rw [toNat_w (by omega), Nat.mod_mod]

theorem shl3_w {n : Nat} (h : n * 8 < 2^64) : w n <<< 3 = w (8 * n) := by
  have := shl_w (n := n) (k := 3) (by decide) (by omega)
  simp only [evalShiftOp] at this
  rw [this]
  congr 1
  omega

/-- After the clear, with two or more words: the table setup. -/
structure SMulti (a : Call) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  many : 2 ≤ words a
  score : env 53 = w a.m
  st : env 97 = a.base + w (stbase a)
  masks : Masks a (view a (contract.space a.m) mw.mem g.init)
  planes : Planes a (view a (contract.space a.m) mw.mem g.init) (start a.x)

/-! ### Masks: loop 6 -/

structure PopM (a : Call) (i : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  many : 2 ≤ words a
  score : env 53 = w a.m
  ctr : env 86 = BitVec.ofNat 64 i
  tab : TabM a i (view a (contract.space a.m) mw.mem g.init)

theorem popm_body {a : Call} (hv : valid contract a = true) {i : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hi : i < a.m) (h : PopM a i env mw g) {c : UInt8} (hc : a.x[i]? = some c) :
    evalG (toCall (contract.space a.m) a) loop6 env mw g =
      ((evalG (toCall (contract.space a.m) a) loop6 env mw g).1,
        {mem := writeStoreWidth mw.mem (a.base + w (8 * (c.toNat * words a + i / 64))) .u64
          (mask ⟨part a i (i / 64), 0, ⟨0, 0⟩⟩ c ||| 1#64 <<< (i % 64))}, .cont,
        ((g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.xo + i)) (LoadWidth.byteWidth .u8)).load (toCall (contract.space a.m) a)
          .ram (a.base + w (8 * (c.toNat * words a + i / 64))) (LoadWidth.byteWidth .u64)).store
            (toCall (contract.space a.m) a) .ram (a.base + w (8 * (c.toNat * words a + i / 64)))
            (StoreWidth.byteWidth .u64)) := by
  have hW := words_small hv
  have hm := m_small hv
  obtain ⟨ha, hin, hgc⟩ := xptr_byte hv hc
  obtain ⟨hld, _⟩ := ld_byte (L := contract) hv h.mem g hin
  have hget : a.input[a.xo + i] = c := by
    rw [Array.getElem?_eq_getElem hin] at hgc
    exact Option.some.inj hgc
  have hk0 : i / 64 < words a := by unfold words; omega
  have hrow := row_lt c.toNat_lt hk0
  have h26 : env 26 = a.xptr := h.fix.get (k := 26) (by decide)
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  have h7 : env 7 = 3#64 := h.fix.get (k := 7) (by decide)
  have h9 : env 9 = 6#64 := h.fix.get (k := 9) (by decide)
  have h14 : env 14 = 63#64 := h.fix.get (k := 14) (by decide)
  let g1 := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.xo + i)) (LoadWidth.byteWidth .u8)
  obtain ⟨hld2, _⟩ := ld_step (g := g1) hv (h.tab c _ hk0)
  have hidx : (byteW c * w (words a) + w (i / 64)) <<< 3 = w (8 * (c.toNat * words a + i / 64)) := by
    rw [byteW_w, mul_w c.toNat_lt hW, w_add, shl3_w (by omega)]
  rw [← evalListG_single]
  unfold loop6
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h26, h28, h5, h7,
    h9, h14, h.ctr, h.ws, ha, hld, hget]
  simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [show BitVec.ofNat 64 i = w i from rfl, shr6 (by omega), and63 (by omega), one_shl_mod, hidx, hld2]

theorem popm_step {a : Call} (hv : valid contract a = true) {i : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hi : i < a.m) (h : PopM a i env mw g) :
    let r := stepG (evalG (toCall (contract.space a.m) a) loop6) 86 (BitVec.ofNat 64 i) env mw g
    r.2.2.1 = .cont ∧ PopM a (i+1) r.1 r.2.1 r.2.2.2 := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hW := words_small hv
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ha, hin, hgc⟩ := xptr_byte hv hc
  obtain ⟨hld, hok⟩ := ld_byte (L := contract) hv h.mem g hin
  have hk0 : i / 64 < words a := by unfold words; omega
  have off : 8 * (c.toNat * words a + i / 64) + 8 ≤ contract.space a.m := by
    have := row_lt c.toNat_lt hk0
    have := h.many
    have hw : words a = (a.m + 63) / 64 := rfl
    show _ ≤ 2048 + 40 * a.m
    omega
  let g1 := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.xo + i)) (LoadWidth.byteWidth .u8)
  obtain ⟨_, hok2⟩ := ld_step (g := g1) hv (h.tab c _ hk0)
  have hb := popm_body hv hi h hc
  intro r
  rw [show r = _ from stepG_cont_eq (by rw [hb])]
  obtain ⟨hview, hsok, hmem⟩ := st_step (g := g1.load (toCall (contract.space a.m) a) .ram
    (a.base + w (8 * (c.toNat * words a + i / 64))) (LoadWidth.byteWidth .u64)) hv off
    (mask ⟨part a i (i / 64), 0, ⟨0, 0⟩⟩ c ||| 1#64 <<< (i % 64)) h.mem
  have kfix := keeps_upd (A := toCall (contract.space a.m) a) (body := loop6) (kept ++ [53]) (by decide) (it := 86)
    (by decide) (BitVec.ofNat 64 i + 1#64) env mw g
  rw [hb]
  dsimp only
  refine ⟨rfl, ⟨⟨fun k hk => (kfix k (List.mem_append_left _ (List.mem_append_left _ hk))).trans (h.fix k hk),
    hmem, by rw [hsok, hok2, hok, h.ok], h.two, (kfix 36 (by decide)).trans h.ws,
    (kfix 38 (by decide)).trans h.top⟩, h.many, (kfix 53 (by decide)).trans h.score, ?_, ?_⟩⟩
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · rw [hview]
    exact tab_step hx hi hc h.tab (by rw [view_size]; show _ ≤ 2048 + 40 * a.m
                                      have := h.many
                                      have hw : words a = (a.m + 63) / 64 := rfl
                                      omega)

/-! ### Initial planes: loop 7 -/

structure Pl (a : Call) (k : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  many : 2 ≤ words a
  score : env 53 = w a.m
  st : env 97 = a.base + w (stbase a)
  off : env 98 = w (16 * k)
  ctr : env 99 = BitVec.ofNat 64 k
  tab : TabM a a.m (view a (contract.space a.m) mw.mem g.init)
  init : ∀ q, q < k → loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a + 16 * q) 8 =
      some (BitVec.allOnes 64) ∧
    loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a + 16 * q + 8) 8 = some 0

theorem pl_step {a : Call} (hv : valid contract a = true) {k : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hk : k < words a) (h : Pl a k env mw g) :
    let r := stepG (evalG (toCall (contract.space a.m) a) loop7) 99 (BitVec.ofNat 64 k) env mw g
    r.2.2.1 = .cont ∧ Pl a (k+1) r.1 r.2.1 r.2.2.2 := by
  have hW := words_small hv
  have room := budget a
  have hsp : contract.space a.m = 2048 + 40 * a.m := rfl
  have h4 : env 4 = 0#64 := h.fix.get (k := 4) (by decide)
  have h10 : env 10 = 8#64 := h.fix.get (k := 10) (by decide)
  have h12 : env 12 = 16#64 := h.fix.get (k := 12) (by decide)
  have h18 : env 18 = 0xffffffffffffffff#64 := h.fix.get (k := 18) (by decide)
  have a0 : a.base + w (stbase a) + w (16 * k) = a.base + w (stbase a + 16 * k) := add_w_add _ _ _
  have a1 : a.base + w (stbase a) + (w (16 * k) + 8#64) = a.base + w (stbase a + 16 * k + 8) := by
    rw [show (8#64 : W) = w 8 from rfl, w_add, add_w_add, Nat.add_assoc]
  have o16 : w (16 * k) + 16#64 = w (16 * (k+1)) := by
    rw [show (16#64 : W) = w 16 from rfl, w_add]; congr 1
  let g1 := g.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 16 * k)) (StoreWidth.byteWidth .u64)
  let g2 := g1.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 16 * k + 8)) (StoreWidth.byteWidth .u64)
  let m1 := writeStoreWidth mw.mem (a.base + w (stbase a + 16 * k)) .u64 0xffffffffffffffff#64
  let m2 := writeStoreWidth m1 (a.base + w (stbase a + 16 * k + 8)) .u64 0#64
  have hb : evalG (toCall (contract.space a.m) a) loop7 env mw g =
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 100 (w (16 * k) + 8#64)) 98
          (w (16 * (k+1))), {mem := m2}, .cont, g2) := by
    rw [← evalListG_single]
    unfold loop7
    run_src
    simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h4, h10, h12,
      h18, h.st, h.off, evalScalarBinOp, a0, a1, o16]
    rfl
  intro r
  rw [show r = _ from stepG_cont hb]
  obtain ⟨v1, o1, c1⟩ := st_step (g := g) hv (off := stbase a + 16 * k) (by omega) 0xffffffffffffffff#64
    h.mem
  obtain ⟨v2, o2, c2⟩ := st_step (g := g1) hv (off := stbase a + 16 * k + 8) (by omega) 0#64 c1
  have hview : view a (contract.space a.m) m2 g2.init = writeBytes (stbase a + 16 * k + 8) 0#64 8
      (writeBytes (stbase a + 16 * k) 0xffffffffffffffff#64 8 (view a (contract.space a.m) mw.mem g.init)) := by
    show view a (contract.space a.m) m2 g2.init = _
    rw [v2, v1]
  have sz : stbase a + 16 * k + 16 ≤ (view a (contract.space a.m) mw.mem g.init).size := by
    rw [view_size]; show _ ≤ 2048 + 40 * a.m; omega
  refine ⟨rfl, ⟨⟨((h.fix.upd (k := 100) rfl _).upd (k := 98) rfl _).upd (k := 99) rfl _, c2,
    o2.trans (o1.trans h.ok), h.two, ?_, ?_⟩, h.many, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.ws
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.top
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.score
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.st
  · simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · intro b q hq
    show loadBytes (view a (contract.space a.m) m2 g2.init) _ 8 = _
    rw [hview, preserve _ _ _ _ _ _ (.inr (by have := table_below (b := b) hq; omega)),
      preserve _ _ _ _ _ _ (.inr (by have := table_below (b := b) hq; omega))]
    exact h.tab b q hq
  · intro q hq
    show loadBytes (view a (contract.space a.m) m2 g2.init) _ 8 = _ ∧
      loadBytes (view a (contract.space a.m) m2 g2.init) _ 8 = _
    rw [hview]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with old | rfl
    · rw [preserve _ _ _ _ _ _ (.inr (by omega)), preserve _ _ _ _ _ _ (.inr (by omega)),
        preserve _ _ _ _ _ _ (.inr (by omega)), preserve _ _ _ _ _ _ (.inr (by omega))]
      exact h.init q old
    · constructor
      · rw [preserve _ _ _ _ _ _ (.inr (by omega)), roundtrip8 _ _ _ (by omega)]
        rfl
      · rw [roundtrip8 _ _ _ (by simp only [writeBytes_size]; omega)]
        rfl

/-! ### The table setup -/

theorem shl11 {W : Nat} (hW : W < 2^25) : w W <<< 11 = w (2048 * W) := by
  have := shl_w (n := W) (k := 11) (by decide) (by omega)
  simp only [evalShiftOp] at this
  rw [this]
  congr 1
  omega

/-- The table setup with two or more words, then the branch on the word count. -/
theorem table_run {a : Call} (hv : valid contract a = true) {env : SEnv} {mw : World} {g : Gh}
    (h : SCleared a env mw g) (hw : 2 ≤ words a) (hsc : env 53 = w a.m)
    (Q : SEnv × World × LoopCtrl × Gh → Prop)
    (hQ : ∀ e' w' g', SMulti a e' w' g' → e' 101 = evalScalarBinOp .eq (w (words a)) 2#64 →
      Q (if e' 101 != 0#64 then evalListG (toCall (contract.space a.m) a) [branch8] e' w' g'
        else evalListG (toCall (contract.space a.m) a) [branch9] e' w' g')) :
    Q (evalListG (toCall (contract.space a.m) a) [branch7] env mw g) := by
  obtain ⟨hx, hy, hmn, -⟩ := valid_extent hv
  have hW := words_small hv
  have hm := m_small hv
  have big : 48 ≤ a.n := by have := h.two; unfold words at hw; omega
  have big64 : 64 < a.m := by unfold words at hw; omega
  have h2 : env 2 = w a.m := h.fix.get (k := 2) (by decide)
  unfold branch7
  run_src
  rw [el_loop]
  have hN1 : (env 2).toNat = a.m := by rw [h2]; exact toNat_w (by omega)
  have hp := loop_inv (A := toCall (contract.space a.m) a) (cnt := 2) (it := 86) (body := loop6) (env := env)
    (mw := mw) (g := g) (PopM a) hN1 (fun k e m g0 hk hp => popm_step hv hk hp)
    ⟨h.toBase.upd (k := 86) rfl _, hw,
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hsc,
      by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      fun b k hk => by
        rw [show part a 0 k = [] by simp [part], mask_nil]
        exact h.zero b k hk (.inl big)⟩
  generalize loopRes (toCall (contract.space a.m) a) 2 86 loop6 env mw g = r1 at hp ⊢
  obtain ⟨e1, w1, g1⟩ := r1
  dsimp only at hp ⊢
  run_src
  rw [el_loop]
  have h36 : e1 36 = w (words a) := hp.ws
  have h11 : e1 11 = 11#64 := hp.fix.get (k := 11) (by decide)
  have h28 : e1 28 = a.base := hp.fix.get (k := 28) (by decide)
  have h4 : e1 4 = 0#64 := hp.fix.get (k := 4) (by decide)
  let e2 := X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot e1 96
    (w (2048 * words a))) 97 (a.base + w (stbase a))) 98 0#64
  have he2 : X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot e1 96
      (evalScalarBinOp .shl (e1 36) (e1 11))) 97
      (evalScalarBinOp .add (X86_64CallLinkSem.updateSlot e1 96 (evalScalarBinOp .shl (e1 36) (e1 11)) 28)
        (X86_64CallLinkSem.updateSlot e1 96 (evalScalarBinOp .shl (e1 36) (e1 11)) 96))) 98
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot e1 96 (evalScalarBinOp .shl (e1 36) (e1 11)))
        97 (evalScalarBinOp .add (X86_64CallLinkSem.updateSlot e1 96 (evalScalarBinOp .shl (e1 36) (e1 11)) 28)
          (X86_64CallLinkSem.updateSlot e1 96 (evalScalarBinOp .shl (e1 36) (e1 11)) 96)) 4) = e2 := by
    simp only [e2, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h36, h11, h28, h4,
      evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, shl11 hW]
    rfl
  rw [he2]
  have hN2 : (e2 36).toNat = words a := by
    simp only [e2, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h36]
    exact toNat_w (by omega)
  have hl := loop_inv (A := toCall (contract.space a.m) a) (cnt := 36) (it := 99) (body := loop7) (env := e2)
    (mw := w1) (g := g1) (Pl a) hN2 (fun k e m g0 hk hp => pl_step hv hk hp)
    ⟨(((hp.toBase.upd (k := 96) rfl _).upd (k := 97) rfl _).upd (k := 98) rfl _).upd (k := 99) rfl _, hw,
      by simp only [e2, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hp.score,
      by simp only [e2, upd_apply, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte],
      by simp only [e2, upd_apply, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte],
      by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      hp.tab, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  generalize loopRes (toCall (contract.space a.m) a) 36 99 loop7 e2 w1 g1 = r2 at hl ⊢
  obtain ⟨e3, w3, g3⟩ := r2
  dsimp only at hl ⊢
  run_src
  apply hQ
  · refine ⟨((hl.toBase.upd (k := 101) rfl _)), hl.many, ?_, ?_, ?_, ?_⟩
    · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hl.score
    · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hl.st
    · intro b _ k hk
      rw [hl.tab b k hk, part_full hx]
    · have st : start a.x = splitWords (words a) a.x := by
        unfold start words
        rw [hx]
        split
        · omega
        · rfl
      rw [st]
      refine ⟨by rw [split_len _ _ (by unfold words; omega), hx]; rfl, ?_⟩
      intro k r hr
      have hk : k < words a := by
        have := (List.getElem?_eq_some_iff.mp hr).1
        rwa [split_len _ _ (by unfold words; omega), hx] at this
      rw [split_get (words a) a.x k hk (by unfold words at hk; omega)] at hr
      cases hr
      exact ⟨rfl, rfl, (hl.init k hk).1, (hl.init k hk).2⟩
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, hl.ws, hl.fix.get (k := 6) (by decide)]
    rfl

end NobleByteLev.Myers.Reg
