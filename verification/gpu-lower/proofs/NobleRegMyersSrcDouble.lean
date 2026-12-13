import NobleRegMyersSrcTable

/-!
Two pattern words (65 ≤ m ≤ 128) in the source program: loop 8 runs word 0
with the incoming edge `first`, word 1 with word 0's add carry and bit 63 of
its horizontal planes, probes the score at bit `(m-1) % 64` of word 1, and
stores the four planes.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleNative.Refine
open NobleByteLev.Myers NobleByteLev
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-! ### Word operations in the order the source computes them -/

theorem or_swap (M X P : W) : M ||| ~~~(X ||| P) = M ||| ~~~(P ||| X) := by
  rw [BitVec.or_comm X P]

theorem w0p (v : Plane) (eq : W) :
    v.m ||| ((((((eq &&& v.p) + v.p) ^^^ v.p) ||| eq) ||| v.p) ^^^ 0xffffffffffffffff#64) =
      (horizontal v eq false).p := by
  rw [xor_lit, horizontal_def, show inject false = 0#64 from rfl, BitVec.add_zero, or_swap]

theorem w0m (v : Plane) (eq : W) :
    v.p &&& ((((eq &&& v.p) + v.p) ^^^ v.p) ||| eq) = (horizontal v eq false).m := by
  rw [horizontal_def, show inject false = 0#64 from rfl, BitVec.add_zero]

theorem w1p (v : Plane) (eq : W) (c : Bool) :
    v.m ||| (((((((eq &&& v.p) + v.p) + w c.toNat) ^^^ v.p) ||| eq) ||| v.p) ^^^
      0xffffffffffffffff#64) = (horizontal v eq c).p := by
  rw [xor_lit, horizontal_def, inject_w, or_swap]

theorem w1m (v : Plane) (eq : W) (c : Bool) :
    v.p &&& (((((eq &&& v.p) + v.p) + w c.toNat) ^^^ v.p) ||| eq) = (horizontal v eq c).m := by
  rw [horizontal_def, inject_w]

/-- Word 0's add carry as the source compares it. -/
theorem src_carry (v : Plane) (eq : W) :
    (if ((eq &&& v.p) + v.p).ult (eq &&& v.p) = true then 1#64 else 0#64) =
      w ((horizontal v eq false).m.getLsbD 63).toNat := by
  rw [← carryOut_eq_mh, ← carry_ult]
  cases ((eq &&& v.p) + v.p).ult (eq &&& v.p) <;> rfl

theorem x0p (v h : Plane) (eq : W) :
    h.m <<< 1 ||| (((eq ||| v.m) ||| (h.p <<< 1 ||| 0x1#64)) ^^^ 0xffffffffffffffff#64) =
      (vertical v h eq first 0).p := by
  rw [xor_lit, vertical_def, show inject first.m <<< 0 = 0#64 from rfl,
    show inject first.p <<< 0 = 0x1#64 from rfl, BitVec.or_zero]

theorem x0m (v h : Plane) (eq : W) :
    (h.p <<< 1 ||| 0x1#64) &&& (eq ||| v.m) = (vertical v h eq first 0).m := by
  rw [vertical_def, show inject first.p <<< 0 = 0x1#64 from rfl]

theorem x1p (v h h' : Plane) (eq : W) (k : Nat) :
    (h.m <<< 1 ||| w (h'.m.getLsbD k).toNat) ||| (((eq ||| v.m) ||| (h.p <<< 1 ||| w (h'.p.getLsbD k).toNat)) ^^^
      0xffffffffffffffff#64) = (vertical v h eq (bits h' k) 0).p := by
  simp only [xor_lit, vertical_def, BitVec.shiftLeft_zero, inject_w, bits]

theorem x1m (v h h' : Plane) (eq : W) (k : Nat) :
    (h.p <<< 1 ||| w (h'.p.getLsbD k).toNat) &&& (eq ||| v.m) = (vertical v h eq (bits h' k) 0).m := by
  simp only [vertical_def, BitVec.shiftLeft_zero, inject_w, bits]

theorem src_probe (x : W) {k : Nat} (hk : k < 64) :
    x >>> k &&& 0x1#64 = w (x.getLsbD k).toNat := by
  have := shr_bit x hk
  simp only [evalAluOp, evalShiftOp] at this
  rw [Nat.mod_eq_of_lt hk, show BitVec.signExtend 64 1#8 = 0x1#64 from rfl] at this
  exact this

theorem shl4_w (b : UInt8) : byteW b <<< 4 = w (16 * b.toNat) := by
  have := shl4 b
  simp only [evalShiftOp] at this
  exact this

/-! ### Text bytes: loop 8 -/

structure Dbl (a : Call) (j : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  w2 : words a = 2
  score : env 53 = w (D a.x (a.y.take j))
  st : env 97 = a.base + w (stbase a)
  ctr : env 102 = BitVec.ofNat 64 j
  masks : Masks a (view a (contract.space a.m) mw.mem g.init)
  rows : ∃ r0 r1, Rows (a.y.take j) [] [r0, r1] a.x ∧
    Planes a (view a (contract.space a.m) mw.mem g.init) [r0, r1]

set_option maxHeartbeats 4000000 in
/-- The body of loop 8 on the planes `r0`, `r1` and text byte `b`. -/
theorem dbl_body {a : Call} (hv : valid contract a = true) {j : Nat} {env : SEnv} {mw : World} {g : Gh}
    (h : Dbl a j env mw g) {b : UInt8} (hb : a.y[j]? = some b) {r0 r1 : Block}
    (pl : Planes a (view a (contract.space a.m) mw.mem g.init) [r0, r1]) :
    let eq0 := eqw a 0 b
    let eq1 := eqw a 1 b
    let h0 := horizontal r0.v eq0 false
    let v0 := vertical r0.v h0 eq0 first 0
    let h1 := horizontal r1.v eq1 (h0.m.getLsbD 63)
    let v1 := vertical r1.v h1 eq1 (bits h0 63) 0
    let sb := a.base + w (stbase a)
    let g1 := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.yo + j)) (LoadWidth.byteWidth .u8)
    let g2 := g1.load (toCall (contract.space a.m) a) .ram (a.base + w (16 * b.toNat)) (LoadWidth.byteWidth .u64)
    let g3 := g2.load (toCall (contract.space a.m) a) .ram (a.base + w (16 * b.toNat + 8)) (LoadWidth.byteWidth .u64)
    let g4 := g3.load (toCall (contract.space a.m) a) .ram sb (LoadWidth.byteWidth .u64)
    let g5 := g4.load (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 8)) (LoadWidth.byteWidth .u64)
    let g6 := g5.load (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 16)) (LoadWidth.byteWidth .u64)
    let g7 := g6.load (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 24)) (LoadWidth.byteWidth .u64)
    let g8 := g7.store (toCall (contract.space a.m) a) .ram sb (StoreWidth.byteWidth .u64)
    let g9 := g8.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 8)) (StoreWidth.byteWidth .u64)
    let g10 := g9.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 16)) (StoreWidth.byteWidth .u64)
    let g11 := g10.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 24)) (StoreWidth.byteWidth .u64)
    let m1 := writeStoreWidth mw.mem sb .u64 v0.p
    let m2 := writeStoreWidth m1 (a.base + w (stbase a + 8)) .u64 v0.m
    let m3 := writeStoreWidth m2 (a.base + w (stbase a + 16)) .u64 v1.p
    let m4 := writeStoreWidth m3 (a.base + w (stbase a + 24)) .u64 v1.m
    evalG (toCall (contract.space a.m) a) loop8 env mw g = ((evalG (toCall (contract.space a.m) a) loop8 env mw g).1,
        {mem := m4}, .cont, g11) ∧
      (evalG (toCall (contract.space a.m) a) loop8 env mw g).1 53 =
        w (D a.x (a.y.take j)) + w (h1.p.getLsbD ((a.m - 1) % 64)).toNat -
          w (h1.m.getLsbD ((a.m - 1) % 64)).toNat := by
  intro eq0 eq1 h0 v0 h1 v1 sb g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 m1 m2 m3 m4
  obtain ⟨lo, hi⟩ := two_m h.w2
  have sb4 : stbase a = 4096 := by unfold stbase; rw [h.w2]
  have mem : b ∈ a.y := List.mem_of_getElem? hb
  have b256 := b.toNat_lt
  obtain ⟨ha, hin, hgb⟩ := yptr_byte hv hb
  obtain ⟨hld, _⟩ := ld_byte (L := contract) hv h.mem g hin
  have hget : a.input[a.yo + j] = b := by
    rw [Array.getElem?_eq_getElem hin] at hgb
    exact Option.some.inj hgb
  obtain ⟨x0, pad0, P0, M0⟩ := pl.2 0 r0 rfl
  obtain ⟨x1, pad1, P1, M1⟩ := pl.2 1 r1 rfl
  have e0 : loadBytes (view a (contract.space a.m) mw.mem g.init) (16 * b.toNat) 8 = some eq0 := by
    have e := h.masks b mem 0 (by rw [h.w2]; omega)
    rw [h.w2, show 8 * (b.toNat * 2 + 0) = 16 * b.toNat by omega] at e
    exact e
  have e1 : loadBytes (view a (contract.space a.m) mw.mem g.init) (16 * b.toNat + 8) 8 = some eq1 := by
    have e := h.masks b mem 1 (by rw [h.w2]; omega)
    rw [h.w2, show 8 * (b.toNat * 2 + 1) = 16 * b.toNat + 8 by omega] at e
    exact e
  have M1' : loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a + 24) 8 = some r1.v.m := by
    rw [show stbase a + 24 = stbase a + 16 * 1 + 8 by omega]; exact M1
  have P1' : loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a + 16) 8 = some r1.v.p := by
    rw [show stbase a + 16 = stbase a + 16 * 1 by omega]; exact P1
  have P0' : loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a) 8 = some r0.v.p := by
    simpa using P0
  have M0' : loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a + 8) 8 = some r0.v.m := by
    simpa using M0
  obtain ⟨le0, _⟩ := ld_step (g := g1) hv e0
  obtain ⟨le1, _⟩ := ld_step (g := g2) hv e1
  obtain ⟨lp0, _⟩ := ld_step (g := g3) hv P0'
  obtain ⟨lm0, _⟩ := ld_step (g := g4) hv M0'
  obtain ⟨lp1, _⟩ := ld_step (g := g5) hv P1'
  obtain ⟨lm1, _⟩ := ld_step (g := g6) hv M1'
  have h27 : env 27 = a.yptr := h.fix.get (k := 27) (by decide)
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h4 : env 4 = 0#64 := h.fix.get (k := 4) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  have h8 : env 8 = 4#64 := h.fix.get (k := 8) (by decide)
  have h10 : env 10 = 8#64 := h.fix.get (k := 10) (by decide)
  have h12 : env 12 = 16#64 := h.fix.get (k := 12) (by decide)
  have h13 : env 13 = 24#64 := h.fix.get (k := 13) (by decide)
  have h14 : env 14 = 63#64 := h.fix.get (k := 14) (by decide)
  have h18 : env 18 = 0xffffffffffffffff#64 := h.fix.get (k := 18) (by decide)
  have tp : ((a.m - 1) % 64) < 64 := Nat.mod_lt _ (by decide)
  have a8 : a.base + w (stbase a) + 8#64 = a.base + w (stbase a + 8) := add_w_add _ _ 8
  have a16 : a.base + w (stbase a) + 16#64 = a.base + w (stbase a + 16) := add_w_add _ _ 16
  have a24 : a.base + w (stbase a) + 24#64 = a.base + w (stbase a + 24) := add_w_add _ _ 24
  have e8 : a.base + (w (16 * b.toNat) + 8#64) = a.base + w (16 * b.toNat + 8) := by
    rw [show (8#64 : W) = w 8 from rfl, w_add]
  rw [← evalListG_single]
  unfold loop8
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h27, h28, h4, h5,
    h8, h10, h12, h13, h14, h18, h.ctr, h.st, h.top, ha, hld, hget]
  simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, shl4_w, BitVec.add_zero, a8, a16,
    a24, e8]
  simp only [le0, le1, lp0, lm0, lp1, lm1]
  simp only [w0p, w0m, src_carry]
  simp only [x0p, x0m, w1p, w1m, shr63_w]
  simp only [x1p, x1m]
  have tmod : (a.m - 1) % 64 % 18446744073709551616 % 64 = (a.m - 1) % 64 := by omega
  simp only [tmod, src_probe _ tp]
  refine ⟨?_, ?_⟩
  · rfl
  · rw [h.score]

theorem dbl_step {a : Call} (hv : valid contract a = true) {j : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hj : j < a.n) (h : Dbl a j env mw g) :
    let r := stepG (evalG (toCall (contract.space a.m) a) loop8) 102 (BitVec.ofNat 64 j) env mw g
    r.2.2.1 = .cont ∧ Dbl a (j+1) r.1 r.2.1 r.2.2.2 := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  obtain ⟨lo, hi⟩ := two_m h.w2
  have sb4 : stbase a = 4096 := by unfold stbase; rw [h.w2]
  have hsp : contract.space a.m = 2048 + 40 * a.m := rfl
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have mem : b ∈ a.y := List.mem_of_getElem? hb
  have b256 := b.toNat_lt
  obtain ⟨r0, r1, rows, pl⟩ := h.rows
  obtain ⟨x0, pad0, P0, M0⟩ := pl.2 0 r0 rfl
  obtain ⟨x1, pad1, P1, M1⟩ := pl.2 1 r1 rfl
  obtain ⟨heq, h53⟩ := dbl_body hv h hb pl
  have model := model2 hx lo hi rows hb x0 pad0 x1 pad1
  -- the ghost: seven loads, then four stores
  obtain ⟨ha, hin, hgb⟩ := yptr_byte hv hb
  obtain ⟨_, ok1⟩ := ld_byte (L := contract) hv h.mem g hin
  have e0 : loadBytes (view a (contract.space a.m) mw.mem g.init) (16 * b.toNat) 8 = some (eqw a 0 b) := by
    have e := h.masks b mem 0 (by rw [h.w2]; omega)
    rw [h.w2, show 8 * (b.toNat * 2 + 0) = 16 * b.toNat by omega] at e
    exact e
  have e1 : loadBytes (view a (contract.space a.m) mw.mem g.init) (16 * b.toNat + 8) 8 = some (eqw a 1 b) := by
    have e := h.masks b mem 1 (by rw [h.w2]; omega)
    rw [h.w2, show 8 * (b.toNat * 2 + 1) = 16 * b.toNat + 8 by omega] at e
    exact e
  have P0' : loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a) 8 = some r0.v.p := by
    simpa using P0
  have M1' : loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a + 24) 8 = some r1.v.m := by
    rw [show stbase a + 24 = stbase a + 16 * 1 + 8 by omega]; exact M1
  have P1' : loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a + 16) 8 = some r1.v.p := by
    rw [show stbase a + 16 = stbase a + 16 * 1 by omega]; exact P1
  have M0' : loadBytes (view a (contract.space a.m) mw.mem g.init) (stbase a + 8) 8 = some r0.v.m := by
    simpa using M0
  let g1 := g.load (toCall (contract.space a.m) a) .ram (a.io + w (a.yo + j)) (LoadWidth.byteWidth .u8)
  let g2 := g1.load (toCall (contract.space a.m) a) .ram (a.base + w (16 * b.toNat)) (LoadWidth.byteWidth .u64)
  let g3 := g2.load (toCall (contract.space a.m) a) .ram (a.base + w (16 * b.toNat + 8)) (LoadWidth.byteWidth .u64)
  let g4 := g3.load (toCall (contract.space a.m) a) .ram (a.base + w (stbase a)) (LoadWidth.byteWidth .u64)
  let g5 := g4.load (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 8)) (LoadWidth.byteWidth .u64)
  let g6 := g5.load (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 16)) (LoadWidth.byteWidth .u64)
  let g7 := g6.load (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 24)) (LoadWidth.byteWidth .u64)
  obtain ⟨_, ok2⟩ := ld_step (g := g1) hv e0
  obtain ⟨_, ok3⟩ := ld_step (g := g2) hv e1
  obtain ⟨_, ok4⟩ := ld_step (g := g3) hv P0'
  obtain ⟨_, ok5⟩ := ld_step (g := g4) hv M0'
  obtain ⟨_, ok6⟩ := ld_step (g := g5) hv P1'
  obtain ⟨_, ok7⟩ := ld_step (g := g6) hv M1'
  let h0 := horizontal r0.v (eqw a 0 b) false
  let v0 := vertical r0.v h0 (eqw a 0 b) first 0
  let h1 := horizontal r1.v (eqw a 1 b) (h0.m.getLsbD 63)
  let v1 := vertical r1.v h1 (eqw a 1 b) (bits h0 63) 0
  let g8 := g7.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a)) (StoreWidth.byteWidth .u64)
  let g9 := g8.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 8)) (StoreWidth.byteWidth .u64)
  let g10 := g9.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 16)) (StoreWidth.byteWidth .u64)
  let m1 := writeStoreWidth mw.mem (a.base + w (stbase a)) .u64 v0.p
  let m2 := writeStoreWidth m1 (a.base + w (stbase a + 8)) .u64 v0.m
  let m3 := writeStoreWidth m2 (a.base + w (stbase a + 16)) .u64 v1.p
  obtain ⟨vw1, so1, c1⟩ := st_step (g := g7) hv (off := stbase a) (by omega) v0.p h.mem
  obtain ⟨vw2, so2, c2⟩ := st_step (g := g8) hv (off := stbase a + 8) (by omega) v0.m c1
  obtain ⟨vw3, so3, c3⟩ := st_step (g := g9) hv (off := stbase a + 16) (by omega) v1.p c2
  obtain ⟨vw4, so4, c4⟩ := st_step (g := g10) hv (off := stbase a + 24) (by omega) v1.m c3
  have kfix := keeps_upd (A := toCall (contract.space a.m) a) (body := loop8) (kept ++ [97]) (by decide) (it := 102)
    (by decide) (BitVec.ofNat 64 j + 1#64) env mw g
  intro r
  rw [show r = _ from stepG_cont_eq (by rw [heq])]
  rw [heq]
  dsimp only
  have hview : view a (contract.space a.m) (writeStoreWidth m3 (a.base + w (stbase a + 24)) .u64 v1.m)
      (g10.store (toCall (contract.space a.m) a) .ram (a.base + w (stbase a + 24)) (StoreWidth.byteWidth .u64)).init =
      writeBytes (stbase a + 24) v1.m 8 (writeBytes (stbase a + 16) v1.p 8 (writeBytes (stbase a + 8) v0.m 8
        (writeBytes (stbase a) v0.p 8 (view a (contract.space a.m) mw.mem g.init)))) := by
    rw [vw4, vw3, vw2, vw1]
    rfl
  have sz : stbase a + 32 ≤ (view a (contract.space a.m) mw.mem g.init).size := by
    rw [view_size, sb4]; omega
  obtain ⟨q0, q1, q2, q3⟩ := put4 (o := stbase a) (P0 := v0.p) (M0 := v0.m) (P1 := v1.p) (M1 := v1.m) sz
  refine ⟨rfl, ⟨⟨fun k hk => (kfix k (List.mem_append_left _ (List.mem_append_left _ hk))).trans (h.fix k hk),
    c4, ?_, h.two, (kfix 36 (by decide)).trans h.ws, (kfix 38 (by decide)).trans h.top⟩, h.w2, ?_,
    (kfix 97 (by decide)).trans h.st, ?_, ?_, ?_⟩⟩
  · rw [so4, so3, so2, so1, ok7, ok6, ok5, ok4, ok3, ok2, ok1, h.ok]
  · rw [upd_apply]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [h53]
    exact model.2
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · intro c cm k hk
    have hc := c.toNat_lt
    have e := h.masks c cm k hk
    rw [h.w2] at hk e ⊢
    rw [hview, below4 (by rw [sb4]; omega)]
    exact e
  · refine ⟨_, _, model.1, by rw [h.w2]; rfl, ?_⟩
    intro k rr hk
    rcases k with _ | _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨x0, rfl, by rw [hview]; exact q0, by rw [hview]; exact q1⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨x1, rfl, by rw [hview]; exact q2,
        by rw [hview, show stbase a + 16 * 1 + 8 = stbase a + 24 by omega]; exact q3⟩
    · simp at hk

/-- Two pattern words: the score after every text byte. -/
theorem branch8_run {a : Call} (hv : valid contract a = true) {env : SEnv} {mw : World} {g : Gh}
    (h : SMulti a env mw g) (hw : words a = 2) :
    (evalG (toCall (contract.space a.m) a) branch8 env mw g).2.2.1 = .cont ∧
      (evalG (toCall (contract.space a.m) a) branch8 env mw g).1 53 = w (D a.x a.y) ∧
      (evalG (toCall (contract.space a.m) a) branch8 env mw g).2.2.2.ok = true := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have hn := n_small hv
  have len : (start a.x).length = 2 := by rw [h.planes.1, hw]
  obtain ⟨r0, r1, hst⟩ : ∃ r0 r1, start a.x = [r0, r1] := by
    revert len
    generalize start a.x = l
    intro len
    match l, len with
    | [r0, r1], _ => exact ⟨r0, r1, rfl⟩
  have pl := h.planes
  rw [hst] at pl
  have st := rows_start a.x
  rw [hst] at st
  rw [← evalListG_single]
  unfold branch8
  rw [el_loop, el_nil]
  dsimp only
  have hN : (env 3).toNat = a.n := by rw [h.fix.get (k := 3) (by decide)]; exact toNat_w (by omega)
  have hd := loop_inv (A := toCall (contract.space a.m) a) (cnt := 3) (it := 102) (body := loop8) (env := env)
    (mw := mw) (g := g) (Dbl a) hN (fun k e m g0 hk hp => dbl_step hv hk hp)
    ⟨h.toBase.upd (k := 102) rfl _, hw,
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h.score]
         rw [show a.y.take 0 = [] from rfl, D_nil, hx],
      by simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact h.st,
      by simp only [upd_apply, beq_self_eq_true, ↓reduceIte],
      h.masks, r0, r1, st, pl⟩
  generalize loopRes (toCall (contract.space a.m) a) 3 102 loop8 env mw g = r at hd ⊢
  obtain ⟨e1, w1, g1⟩ := r
  dsimp only at hd ⊢
  refine ⟨(by first | trivial | rfl), ?_, hd.ok⟩
  rw [hd.score, List.take_of_length_le (by omega)]

end NobleByteLev.Myers.Reg
