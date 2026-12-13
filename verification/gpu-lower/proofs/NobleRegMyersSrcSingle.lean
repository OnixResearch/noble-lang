import NobleRegMyersSrcClear

/-!
One pattern word (2 ≤ m ≤ 64) in the source program: the masks (loop 4)
and one Myers step per text byte (loop 5). The pattern occupies the top `m`
bits, the mask of letter `b` is the scratch word at `8·b`.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleNative.Refine
open NobleByteLev.Myers NobleByteLev
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-- The horizontal planes, in the order the source computes them. -/
theorem src_horiz (P M eq : W) :
    M ||| ((P ||| (((P + (eq &&& P)) ^^^ P) ||| eq)) ^^^ 0xffffffffffffffff#64) =
        (horizontal ⟨P, M⟩ eq false).p ∧
    P &&& (((P + (eq &&& P)) ^^^ P) ||| eq) = (horizontal ⟨P, M⟩ eq false).m := by
  simp only [horizontal, inject, xor_lit]
  constructor
  · simp [BitVec.add_comm]
  · simp [BitVec.add_comm]

/-- The next planes, in the order the source computes them. -/
theorem src_vert (P M eq : W) (h : Plane) (pad : Nat) :
    h.m <<< 1 ||| (((h.p <<< 1 ||| 1#64 <<< pad) ||| (eq ||| M)) ^^^ 0xffffffffffffffff#64) =
        (vertical ⟨P, M⟩ h eq first pad).p ∧
    (h.p <<< 1 ||| 1#64 <<< pad) &&& (eq ||| M) = (vertical ⟨P, M⟩ h eq first pad).m := by
  simp only [vertical, shiftIn, inject, first, xor_lit]
  constructor
  · simp [BitVec.or_comm]
  · rfl

theorem shr63_w (x : W) : x >>> 63 = w (x.getLsbD 63).toNat := by
  have := shr63 x
  simp only [evalShiftOp] at this
  exact this

/-! ### Masks: loop 4 -/

structure Pop (a : Call) (i : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  one : words a = 1
  score : env 53 = w a.m
  lead : env 56 = 1#64 <<< (64 - a.m)
  ctr : env 57 = BitVec.ofNat 64 i
  tab : Tab a i (view a (contract.space a.m) mw.mem g.init)

theorem pop_step {a : Call} (hv : valid contract a = true) {i : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hi : i < a.m) (h : Pop a i env mw g) :
    let r := stepG (evalG (toCall (contract.space a.m) a) loop4) 57 (BitVec.ofNat 64 i) env mw g
    r.2.2.1 = .cont ∧ Pop a (i+1) r.1 r.2.1 r.2.2.2 := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have h64 : a.m ≤ 64 := by have := h.one; unfold words at this; omega
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ha, hin, hgc⟩ := xptr_byte hv hc
  obtain ⟨hld, hok⟩ := ld_byte (L := contract) hv h.mem g hin
  have hget : a.input[a.xo + i] = c := by
    rw [Array.getElem?_eq_getElem hin] at hgc
    exact Option.some.inj hgc
  have h26 : env 26 = a.xptr := h.fix.get (k := 26) (by decide)
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h7 : env 7 = 3#64 := h.fix.get (k := 7) (by decide)
  have hsz : 8 * c.toNat + 8 ≤ contract.space a.m := fits_byte c a.m
  have hmask := h.tab c (.inr (.inl (List.mem_of_getElem? hc)))
  let g1 := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.xo + i)) (LoadWidth.byteWidth .u8)
  obtain ⟨hld2, hok2⟩ := ld_step (g := g1) hv hmask
  have hi64 : (BitVec.ofNat 64 i).toNat % 64 = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hb : evalG (toCall (contract.space a.m) a) loop4 env mw g =
      (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot
          (X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 58 (byteW c)) 59 (w (8 * c.toNat)))
          60 (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ c)) 61 (1#64 <<< (64 - a.m) <<< i)) 62
          (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ c ||| 1#64 <<< (64 - a.m) <<< i),
        {mem := writeStoreWidth mw.mem (a.base + w (8 * c.toNat)) .u64
          (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ c ||| 1#64 <<< (64 - a.m) <<< i)}, .cont,
        (g1.load (toCall (contract.space a.m) a) .ram (a.base + w (8 * c.toNat)) (LoadWidth.byteWidth .u64)).store (toCall (contract.space a.m) a)
          .ram (a.base + w (8 * c.toNat)) (StoreWidth.byteWidth .u64)) := by
    rw [← evalListG_single]
    unfold loop4
    run_src
    simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h26, h28, h7,
      h.ctr, h.lead, ha, hld, hget]
    simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, byte_shl3]
    rw [hld2]
    simp only [BitVec.toNat_ofNat] at hi64
    rw [hi64]
  intro r
  rw [show r = _ from stepG_cont hb]
  obtain ⟨hview, hsok, hmem⟩ := st_step (g := g1.load (toCall (contract.space a.m) a) .ram (a.base + w (8 * c.toNat))
    (LoadWidth.byteWidth .u64)) hv hsz (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ c ||| 1#64 <<< (64 - a.m) <<< i)
    h.mem
  refine ⟨rfl, ⟨⟨(((((h.fix.upd (k := 58) rfl _).upd (k := 59) rfl _).upd (k := 60) rfl _).upd (k := 61) rfl _
    ).upd (k := 62) rfl _).upd (k := 57) rfl _, hmem, by rw [hsok, hok2, hok, h.ok], h.two, ?_, ?_⟩,
    h.one, ?_, ?_, ?_, ?_⟩⟩
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.ws
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.top
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.score
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.lead
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · simp only [hview]
    exact tab_step1 hx hi hc h.tab (by rw [view_size]; show 2048 ≤ 2048 + 40 * a.m; omega)

/-! ### Text bytes: loop 5 -/

structure Row (a : Call) (j : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  one : words a = 1
  score : env 53 = w (D a.x (a.y.take j))
  lead : env 56 = 1#64 <<< (64 - a.m)
  ctr : env 65 = BitVec.ofNat 64 j
  rows : Rows (a.y.take j) [] [blk a (env 63) (env 64)] a.x
  tab : ∀ b, b ∈ a.y →
    loadBytes (view a (contract.space a.m) mw.mem g.init) (8 * b.toNat) 8 = some (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b)

/-- The body of loop 5: one Myers step and the score update. -/
theorem row_body {a : Call} (hv : valid contract a = true) {j : Nat} {env : SEnv} {mw : World} {g : Gh}
    (h : Row a j env mw g) {b : UInt8} (hbj : a.y[j]? = some b) :
    (evalG (toCall (contract.space a.m) a) loop5 env mw g).2.2.1 = .cont ∧
      (evalG (toCall (contract.space a.m) a) loop5 env mw g).2.1 = mw ∧
      (evalG (toCall (contract.space a.m) a) loop5 env mw g).2.2.2 =
        (g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.yo + j)) (LoadWidth.byteWidth .u8)).load (toCall (contract.space a.m) a)
          .ram (a.base + w (8 * b.toNat)) (LoadWidth.byteWidth .u64) ∧
      (evalG (toCall (contract.space a.m) a) loop5 env mw g).1 53 = w (D a.x (a.y.take (j+1))) ∧
      (evalG (toCall (contract.space a.m) a) loop5 env mw g).1 63 =
        (vertical ⟨env 63, env 64⟩ (horizontal ⟨env 63, env 64⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false)
          (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) first (64 - a.m)).p ∧
      (evalG (toCall (contract.space a.m) a) loop5 env mw g).1 64 =
        (vertical ⟨env 63, env 64⟩ (horizontal ⟨env 63, env 64⟩ (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) false)
          (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) first (64 - a.m)).m := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have h64 : a.m ≤ 64 := by have := h.one; unfold words at this; omega
  obtain ⟨ha, hin, hgb⟩ := yptr_byte hv hbj
  obtain ⟨hld, hok⟩ := ld_byte (L := contract) hv h.mem g hin
  have hget : a.input[a.yo + j] = b := by
    rw [Array.getElem?_eq_getElem hin] at hgb
    exact Option.some.inj hgb
  have h27 : env 27 = a.yptr := h.fix.get (k := 27) (by decide)
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  have h7 : env 7 = 3#64 := h.fix.get (k := 7) (by decide)
  have h14 : env 14 = 63#64 := h.fix.get (k := 14) (by decide)
  have h18 : env 18 = 0xffffffffffffffff#64 := h.fix.get (k := 18) (by decide)
  let eq := mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b
  let g1 := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.yo + j)) (LoadWidth.byteWidth .u8)
  obtain ⟨hld2, hok2⟩ := ld_step (g := g1) hv (h.tab b (List.mem_of_getElem? hbj))
  let P := env 63
  let M := env 64
  let hz := horizontal ⟨P, M⟩ eq false
  have hh := src_horiz P M eq
  have hvv := src_vert P M eq hz (64 - a.m)
  have model := model_row (P := P) (M := M) h.two hx h64 h.rows hbj
  rw [← evalListG_single]
  unfold loop5
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h27, h28, h5,
    h7, h14, h18, h.ctr, h.lead, h.score, ha, hld, hget]
  simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, byte_shl3]
  rw [hld2]
  refine ⟨(by first | trivial | rfl), (by first | trivial | rfl), (by first | trivial | rfl), ?_, ?_, ?_⟩
  · rw [hh.1, hh.2, shr63_w, shr63_w]
    exact model.2
  · rw [hh.1, hh.2]; exact hvv.1
  · rw [hh.1]; exact hvv.2

theorem row_step {a : Call} (hv : valid contract a = true) {j : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hj : j < a.n) (h : Row a j env mw g) :
    let r := stepG (evalG (toCall (contract.space a.m) a) loop5) 65 (BitVec.ofNat 64 j) env mw g
    r.2.2.1 = .cont ∧ Row a (j+1) r.1 r.2.1 r.2.2.2 := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have h64 : a.m ≤ 64 := by have := h.one; unfold words at this; omega
  obtain ⟨b, hbj⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ha, hin, hgb⟩ := yptr_byte hv hbj
  obtain ⟨hld, hok⟩ := ld_byte (L := contract) hv h.mem g hin
  have hget : a.input[a.yo + j] = b := by
    rw [Array.getElem?_eq_getElem hin] at hgb
    exact Option.some.inj hgb
  have h27 : env 27 = a.yptr := h.fix.get (k := 27) (by decide)
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  have h7 : env 7 = 3#64 := h.fix.get (k := 7) (by decide)
  have h14 : env 14 = 63#64 := h.fix.get (k := 14) (by decide)
  have h18 : env 18 = 0xffffffffffffffff#64 := h.fix.get (k := 18) (by decide)
  let eq := mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b
  let g1 := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.yo + j)) (LoadWidth.byteWidth .u8)
  obtain ⟨hld2, hok2⟩ := ld_step (g := g1) hv (h.tab b (List.mem_of_getElem? hbj))
  let P := env 63
  let M := env 64
  let hz := horizontal ⟨P, M⟩ eq false
  have hh := src_horiz P M eq
  have hvv := src_vert P M eq hz (64 - a.m)
  have model := model_row (P := P) (M := M) h.two hx h64 h.rows hbj
  have hb := row_body hv h hbj
  obtain ⟨hc, hw, hg, h53, h63, h64⟩ := hb
  intro r
  rw [show r = _ from stepG_cont_eq hc]
  have kfix := keeps_upd (A := toCall (contract.space a.m) a) (body := loop5) (kept ++ [56]) (by decide) (it := 65)
    (by decide) (BitVec.ofNat 64 j + 1#64) env mw g
  have hfix : Fixed a ptrs (X86_64CallLinkSem.updateSlot (evalG (toCall (contract.space a.m) a) loop5 env mw g).1 65
      (BitVec.ofNat 64 j + 1#64)) := fun k hk =>
    (kfix k (List.mem_append_left _ (List.mem_append_left _ hk))).trans (h.fix k hk)
  have hk36 := (kfix 36 (by decide)).trans h.ws
  have hk38 := (kfix 38 (by decide)).trans h.top
  have hk56 := (kfix 56 (by decide)).trans h.lead
  have hmem : LevMem a (evalG (toCall (contract.space a.m) a) loop5 env mw g).2.1.mem := by rw [hw]; exact h.mem
  have hok3 : (evalG (toCall (contract.space a.m) a) loop5 env mw g).2.2.2.ok = true := by
    rw [hg]; exact hok2.trans (hok.trans h.ok)
  have hsc : X86_64CallLinkSem.updateSlot (evalG (toCall (contract.space a.m) a) loop5 env mw g).1 65
      (BitVec.ofNat 64 j + 1#64) 53 = w (D a.x (a.y.take (j+1))) := by
    simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h53
  have hct : X86_64CallLinkSem.updateSlot (evalG (toCall (contract.space a.m) a) loop5 env mw g).1 65
      (BitVec.ofNat 64 j + 1#64) 65 = BitVec.ofNat 64 (j+1) := by
    simp only [upd_apply, beq_self_eq_true, ↓reduceIte]; exact w_succ_bv j
  have hrows : Rows (a.y.take (j+1)) [] [blk a
      (X86_64CallLinkSem.updateSlot (evalG (toCall (contract.space a.m) a) loop5 env mw g).1 65 (BitVec.ofNat 64 j + 1#64) 63)
      (X86_64CallLinkSem.updateSlot (evalG (toCall (contract.space a.m) a) loop5 env mw g).1 65 (BitVec.ofNat 64 j + 1#64) 64)]
      a.x := by
    rw [upd_apply, upd_apply]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [h63, h64]
    exact model.1
  dsimp only
  refine ⟨rfl, ⟨⟨?_, ?_, ?_, h.two, ?_, ?_⟩, h.one, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hfix
  · exact hmem
  · exact hok3
  · exact hk36
  · exact hk38
  · exact hsc
  · exact hk56
  · exact hct
  · exact hrows
  · intro c mem
    rw [hw, hg]
    exact h.tab c mem

/-! ### The single-word branch -/

theorem pad_val {m : Nat} (h1 : 2 ≤ m) (h : m ≤ 64) :
    1#64 <<< ((64#64 - w m).toNat % 64) = 1#64 <<< (64 - m) := by
  have e : (64#64 - w m : W).toNat = 64 - m := by
    simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : m < 2^64)]
    omega
  rw [e, Nat.mod_eq_of_lt (by omega)]

theorem branch6_run {a : Call} (hv : valid contract a = true) {env : SEnv} {mw : World} {g : Gh}
    (h : SCleared a env mw g) (hw1 : words a = 1) (hsc : env 53 = w a.m) :
    (evalG (toCall (contract.space a.m) a) branch6 env mw g).2.2.1 = .cont ∧
      (evalG (toCall (contract.space a.m) a) branch6 env mw g).1 53 = w (D a.x a.y) ∧
      (evalG (toCall (contract.space a.m) a) branch6 env mw g).2.2.2.ok = true := by
  obtain ⟨hx, hy, hmn, -⟩ := valid_extent hv
  have hm := m_small hv
  have hn := n_small hv
  have h64 : a.m ≤ 64 := by unfold words at hw1; omega
  have h2m := h.two
  have h2 : env 2 = w a.m := h.fix.get (k := 2) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  have h16 : env 16 = 64#64 := h.fix.get (k := 16) (by decide)
  rw [← evalListG_single]
  unfold branch6
  run_src
  rw [el_loop]
  run_src
  rw [el_loop, el_nil]
  dsimp only
  let e0 := X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot env 55
    (evalScalarBinOp .sub (env 16) (env 2))) 56
    (evalScalarBinOp .shl (X86_64CallLinkSem.updateSlot env 55 (evalScalarBinOp .sub (env 16) (env 2)) 5)
      (X86_64CallLinkSem.updateSlot env 55 (evalScalarBinOp .sub (env 16) (env 2)) 55))
  have hlead : e0 56 = 1#64 <<< (64 - a.m) := by
    simp only [e0, upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h5, h16, h2,
      evalScalarBinOp]
    exact pad_val h.two h64
  have hN1 : (e0 2).toNat = a.m := by
    simp only [e0, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2]
    exact toNat_w (by omega)
  have hp := loop_inv (A := toCall (contract.space a.m) a) (cnt := 2) (it := 57) (body := loop4) (env := e0)
    (mw := mw) (g := g) (Pop a) hN1 (fun k e m g0 hk hp => pop_step hv hk hp)
    ⟨((h.toBase.upd (k := 55) rfl _).upd (k := 56) rfl _).upd (k := 57) rfl _, hw1,
      by simp only [e0, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hsc,
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hlead,
      by simp only [upd_apply, beq_self_eq_true, ↓reduceIte], fun b which => by
        rw [show a.x.take 0 = [] from rfl, mask_nil]
        have := h.zero b 0 (by rw [hw1]; decide) which
        rwa [hw1, show 8 * (b.toNat * 1 + 0) = 8 * b.toNat by omega] at this⟩
  generalize loopRes (toCall (contract.space a.m) a) 2 57 loop4 e0 mw g = r1 at hp ⊢
  obtain ⟨e1, w1, g1⟩ := r1
  dsimp only at hp ⊢
  let e2 := X86_64CallLinkSem.updateSlot (X86_64CallLinkSem.updateSlot e1 63 0xffffffffffffffff#64) 64 0#64
  have hN2 : (e2 3).toNat = a.n := by
    simp only [e2, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp.fix.get (k := 3) (by decide)]
    exact toNat_w (by omega)
  have hr := loop_inv (A := toCall (contract.space a.m) a) (cnt := 3) (it := 65) (body := loop5) (env := e2)
    (mw := w1) (g := g1) (Row a) hN2 (fun k e m g0 hk hp => row_step hv hk hp)
    ⟨((hp.toBase.upd (k := 63) rfl _).upd (k := 64) rfl _).upd (k := 65) rfl _, hw1, ?_, ?_,
      by simp only [upd_apply, beq_self_eq_true, ↓reduceIte], ?_, fun b mem => ?_⟩
  · generalize loopRes (toCall (contract.space a.m) a) 3 65 loop5 e2 w1 g1 = r2 at hr ⊢
    obtain ⟨e3, w3, g3⟩ := r2
    dsimp only at hr ⊢
    refine ⟨(by first | trivial | rfl), ?_, hr.ok⟩
    rw [hr.score, List.take_of_length_le (by omega)]
  · simp only [e2, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp.score]
    rw [show a.y.take 0 = [] from rfl, D_nil, hx]
  · simp only [e2, upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hp.lead
  · simp only [e2, upd_apply, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (0xffffffffffffffff#64 : W) = BitVec.allOnes 64 by decide]
    have st := rows_start a.x
    unfold start at st
    split at st
    · rw [hx] at st; exact st
    · rename_i no
      exact (no ⟨by omega, by omega⟩).elim
  · rw [← List.take_of_length_le (show a.x.length ≤ a.m by omega)]
    exact hp.tab b (.inr (.inr mem))

end NobleByteLev.Myers.Reg
