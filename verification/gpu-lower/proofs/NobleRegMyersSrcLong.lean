import NobleRegMyersSrcDouble

/-!
Three or more pattern words (m ≥ 129) in the source program: for each text
byte (loop 9) the words below the top run with the add carry and the
shifted-in edge bits in slots 155..157 (loop 10), then the top word probes
the score at bit `(m-1) % 64`.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Refine
open NobleByteLev.Myers NobleByteLev
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-- A word's add carry with an incoming carry: the two comparisons ORed. -/
theorem src_carry_in (v : Plane) (eq : W) (c : Bool) :
    (if ((eq &&& v.p) + v.p).ult (eq &&& v.p) = true then 1#64 else 0#64) |||
      (if (((eq &&& v.p) + v.p) + w c.toNat).ult ((eq &&& v.p) + v.p) = true then 1#64 else 0#64) =
    w ((horizontal v eq c).m.getLsbD 63).toNat := by
  rw [← carryOut_eq_mh]
  simp only [carryOut, inject_w]
  cases ((eq &&& v.p) + v.p).ult (eq &&& v.p) <;>
    cases (((eq &&& v.p) + v.p) + w c.toNat).ult ((eq &&& v.p) + v.p) <;> rfl

theorem xcp (v h : Plane) (eq : W) (c : Edge) :
    (h.m <<< 1 ||| w c.m.toNat) ||| (((eq ||| v.m) ||| (h.p <<< 1 ||| w c.p.toNat)) ^^^
      0xffffffffffffffff#64) = (vertical v h eq c 0).p := by
  simp only [xor_lit, vertical_def, BitVec.shiftLeft_zero, inject_w]

theorem xcm (v h : Plane) (eq : W) (c : Edge) :
    (h.p <<< 1 ||| w c.p.toNat) &&& (eq ||| v.m) = (vertical v h eq c 0).m := by
  simp only [vertical_def, BitVec.shiftLeft_zero, inject_w]

theorem sub_one_w {n : Nat} (h1 : 1 ≤ n) (hn : n < 2^64) : w n - 0x1#64 = w (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_w hn, show (0x1#64 : W).toNat = 1 from rfl, toNat_w (by omega)]
  omega

/-! ### Invariants -/

/-- Kept through every text byte with three or more words. -/
structure LB (a : Call) (env : SEnv) (mw : World) (g : Gh) : Prop extends Base a env mw g where
  three : 3 ≤ words a
  st : env 97 = a.base + w (stbase a)
  wm : env 153 = w (words a - 1)
  w8 : env 154 = w (8 * words a)

/-- At the head of loop 10 in text byte `j` (= `b`) before word `k`. -/
structure Inn (a : Call) (j : Nat) (b : UInt8) (rs : List Block) (k : Nat) (env : SEnv) (mw : World)
    (g : Gh) : Prop extends LB a env mw g where
  lt : j < a.n
  hb : a.y[j]? = some b
  kw : k < words a
  len : rs.length = words a
  ctr : env 158 = BitVec.ofNat 64 j
  score : env 53 = w (D a.x (a.y.take j))
  kc : env 163 = BitVec.ofNat 64 k
  row : env 161 = w (8 * (b.toNat * words a + k))
  off : env 162 = w (16 * k)
  cin : env 155 = w (NobleByteLev.advance b (rs.take k) first).2.m.toNat
  cp : env 156 = w (NobleByteLev.advance b (rs.take k) first).2.p.toNat
  cm : env 157 = w (NobleByteLev.advance b (rs.take k) first).2.m.toNat
  masks : Masks a (view a (layout.space a.m) mw.mem g.init)
  rows : Rows (a.y.take j) [] rs a.x
  planes : Planes a (view a (layout.space a.m) mw.mem g.init)
    ((NobleByteLev.advance b (rs.take k) first).1 ++ rs.drop k)

/-- At the head of loop 9 after `j` text bytes. -/
structure Lng (a : Call) (j : Nat) (env : SEnv) (mw : World) (g : Gh) : Prop extends LB a env mw g where
  ctr : env 158 = BitVec.ofNat 64 j
  score : env 53 = w (D a.x (a.y.take j))
  masks : Masks a (view a (layout.space a.m) mw.mem g.init)
  rows : ∃ rs, Rows (a.y.take j) [] rs a.x ∧ Planes a (view a (layout.space a.m) mw.mem g.init) rs

/-! ### Words below the top: loop 10 -/

set_option maxHeartbeats 4000000 in
/-- The body of loop 10 on word `k` with planes `r` and incoming edge `c`. -/
theorem inn_body {a : Call} (hv : valid layout a = true) {j : Nat} {b : UInt8} {rs : List Block} {k : Nat}
    {env : SEnv} {mw : World} {g : Gh} (h : Inn a j b rs k env mw g) {c : Edge} {r : Block}
    (hc : env 155 = w c.m.toNat) (hp : env 156 = w c.p.toNat) (hm : env 157 = w c.m.toNat)
    (lp : loadBytes (view a (layout.space a.m) mw.mem g.init) (stbase a + 16 * k) 8 = some r.v.p)
    (lm : loadBytes (view a (layout.space a.m) mw.mem g.init) (stbase a + 16 * k + 8) 8 = some r.v.m) :
    let eq := eqw a k b
    let hz := horizontal r.v eq c.m
    let v := vertical r.v hz eq c 0
    let g1 := g.load a (layout.space a.m) .ram (a.base + w (8 * (b.toNat * words a + k)))
      (LoadWidth.byteWidth .u64)
    let g2 := g1.load a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k)) (LoadWidth.byteWidth .u64)
    let g3 := g2.load a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k + 8)) (LoadWidth.byteWidth .u64)
    let g4 := g3.store a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k)) (StoreWidth.byteWidth .u64)
    let g5 := g4.store a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k + 8))
      (StoreWidth.byteWidth .u64)
    let m1 := writeStoreWidth mw.mem (a.base + w (stbase a + 16 * k)) .u64 v.p
    let m2 := writeStoreWidth m1 (a.base + w (stbase a + 16 * k + 8)) .u64 v.m
    evalG a (layout.space a.m) loop10 env mw g = ((evalG a (layout.space a.m) loop10 env mw g).1,
        {mem := m2}, .cont, g5) ∧
      (evalG a (layout.space a.m) loop10 env mw g).1 155 = w (hz.m.getLsbD 63).toNat ∧
      (evalG a (layout.space a.m) loop10 env mw g).1 156 = w (hz.p.getLsbD 63).toNat ∧
      (evalG a (layout.space a.m) loop10 env mw g).1 157 = w (hz.m.getLsbD 63).toNat ∧
      (evalG a (layout.space a.m) loop10 env mw g).1 161 = w (8 * (b.toNat * words a + k) + 8) ∧
      (evalG a (layout.space a.m) loop10 env mw g).1 162 = w (16 * k + 16) := by
  intro eq hz v g1 g2 g3 g4 g5 m1 m2
  have mem : b ∈ a.y := List.mem_of_getElem? h.hb
  have e := h.masks b mem k h.kw
  obtain ⟨le, _⟩ := ld_step (g := g) hv e
  obtain ⟨lpp, _⟩ := ld_step (g := g1) hv lp
  obtain ⟨lmm, _⟩ := ld_step (g := g2) hv lm
  have h28 : env 28 = a.base := h.fix.get (k := 28) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  have h10 : env 10 = 8#64 := h.fix.get (k := 10) (by decide)
  have h12 : env 12 = 16#64 := h.fix.get (k := 12) (by decide)
  have h14 : env 14 = 63#64 := h.fix.get (k := 14) (by decide)
  have h18 : env 18 = 0xffffffffffffffff#64 := h.fix.get (k := 18) (by decide)
  have a0 : a.base + w (stbase a) + w (16 * k) = a.base + w (stbase a + 16 * k) := addr_cat _ _ _
  have a1 : a.base + w (stbase a) + (w (16 * k) + 8#64) = a.base + w (stbase a + 16 * k + 8) :=
    addr_m _ _ _
  have o8 : w (8 * (b.toNat * words a + k)) + 8#64 = w (8 * (b.toNat * words a + k) + 8) := by
    rw [show (8#64 : W) = w 8 from rfl, w_add]
  have o16 : w (16 * k) + 16#64 = w (16 * k + 16) := by
    rw [show (16#64 : W) = w 16 from rfl, w_add]
  rw [← evalListG_single]
  unfold loop10
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h28, h5, h10, h12,
    h14, h18, h.st, h.row, h.off, hc, hp, hm]
  simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, a0, a1, o8, o16]
  simp only [le, lpp, lmm]
  simp only [src_carry_in, w1p, w1m]
  simp only [shr63_w, xcp, xcm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

/-- The slots every text byte keeps. -/
def lbKept : List Nat := kept ++ [97, 153, 154]

/-- The slots loop 10 keeps. -/
def innKept : List Nat := lbKept ++ [158, 53]

theorem LB.keep {a : Call} {env e' : SEnv} {mw mw' : World} {g g' : Gh} (h : LB a env mw g)
    (he : ∀ k ∈ lbKept, e' k = env k) (hm : CallMem a mw'.mem) (ok : g'.ok = true) :
    LB a e' mw' g' :=
  ⟨⟨fun k hk => (he k (List.mem_append_left _ (List.mem_append_left _ hk))).trans (h.fix k hk), hm, ok, h.two,
    (he 36 (by decide)).trans h.ws, (he 38 (by decide)).trans h.top⟩, h.three,
    (he 97 (by decide)).trans h.st, (he 153 (by decide)).trans h.wm, (he 154 (by decide)).trans h.w8⟩

/-- One word below the top. -/
theorem inn_step {a : Call} (hv : valid layout a = true) {j : Nat} {b : UInt8} {rs : List Block} {k : Nat}
    {env : SEnv} {mw : World} {g : Gh} (kl : k + 1 < words a) (h : Inn a j b rs k env mw g) :
    let r := stepG (evalG a (layout.space a.m) loop10) 163 (BitVec.ofNat 64 k) env mw g
    r.2.2.1 = .cont ∧ Inn a j b rs (k+1) r.1 r.2.1 r.2.2.2 := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hw : words a = (a.m + 63) / 64 := rfl
  obtain ⟨fits, room⟩ := offsets (b := b) (show k + 1 ≤ words a by omega)
  have hsp : layout.space a.m = 2048 + 40 * a.m := rfl
  have mem : b ∈ a.y := List.mem_of_getElem? h.hb
  have rk : k < rs.length := by rw [h.len]; omega
  obtain ⟨done, c, hD⟩ : ∃ done c, NobleByteLev.advance b (rs.take k) first = (done, c) := ⟨_, _, rfl⟩
  have dlen : done.length = k := by
    have := advance_length b (rs.take k) first
    rw [hD, List.length_take] at this
    dsimp only at this
    omega
  obtain ⟨r, hr⟩ : ∃ r, rs[k]? = some r := ⟨_, List.getElem?_eq_getElem rk⟩
  have drop : rs.drop k = r :: rs.drop (k+1) := by
    rw [List.drop_eq_getElem_cons rk]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem rk).symm.trans hr)
  have take : rs.take (k+1) = rs.take k ++ [r] := by rw [List.take_add_one, hr]; rfl
  have pl := h.planes
  rw [hD, drop] at pl
  dsimp only at pl
  obtain ⟨x0, pad0, lp, lm⟩ := pl.2 k r (by rw [← dlen]; exact mid_at)
  have cin := h.cin
  have cp := h.cp
  have cm := h.cm
  rw [hD] at cin cp cm
  dsimp only at cin cp cm
  obtain ⟨heq, s155, s156, s157, s161, s162⟩ := inn_body hv h cin cp cm lp lm
  have mk : mask r b = eqw a k b := mask_congr x0 pad0 b
  have l64 : r.x.length = 64 := by
    rw [x0]; unfold block; rw [List.length_take, List.length_drop, hx]; omega
  have out : (update r c b).2 = bits (horizontal r.v (eqw a k b) c.m) 63 := by
    rw [update_full r c b l64, mk] <;> rfl
  have hr' : (update r c b).1 =
      ⟨r.x, 0, vertical r.v (horizontal r.v (eqw a k b) c.m) (eqw a k b) c 0⟩ := by
    rw [update_fst, mk, pad0]
  have adv : NobleByteLev.advance b (rs.take (k+1)) first = (done ++ [(update r c b).1], (update r c b).2) := by
    rw [take, advance_snoc, hD]
  let hz := horizontal r.v (eqw a k b) c.m
  let v := vertical r.v hz (eqw a k b) c 0
  let g1 := g.load a (layout.space a.m) .ram (a.base + w (8 * (b.toNat * words a + k)))
    (LoadWidth.byteWidth .u64)
  let g2 := g1.load a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k)) (LoadWidth.byteWidth .u64)
  let g3 := g2.load a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k + 8)) (LoadWidth.byteWidth .u64)
  let g4 := g3.store a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k)) (StoreWidth.byteWidth .u64)
  let m1 := writeStoreWidth mw.mem (a.base + w (stbase a + 16 * k)) .u64 v.p
  obtain ⟨_, ok1⟩ := ld_step (g := g) hv (h.masks b mem k h.kw)
  obtain ⟨_, ok2⟩ := ld_step (g := g1) hv lp
  obtain ⟨_, ok3⟩ := ld_step (g := g2) hv lm
  obtain ⟨vw1, so1, c1⟩ := st_step (g := g3) hv (off := stbase a + 16 * k) (by omega) v.p h.mem
  obtain ⟨vw2, so2, c2⟩ := st_step (g := g4) hv (off := stbase a + 16 * k + 8) (by omega) v.m c1
  have keep := keeps_upd (a := a) (sp := layout.space a.m) (body := loop10) innKept (by decide)
    (it := 163) (by decide) (BitVec.ofNat 64 k + 1#64) env mw g
  have sz : stbase a + 16 * done.length + 16 ≤ (view a (layout.space a.m) mw.mem g.init).size := by
    rw [view_size, dlen, hsp]; exact room
  have pl' := planes_step pl (r' := ⟨r.x, 0, v⟩) rfl pad0.symm sz
  rw [dlen] at pl'
  intro rr
  rw [show rr = _ from stepG_cont_eq (by rw [heq])]
  rw [heq]
  dsimp only
  have hview : view a (layout.space a.m) (writeStoreWidth m1 (a.base + w (stbase a + 16 * k + 8)) .u64 v.m)
      (g4.store a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k + 8)) (StoreWidth.byteWidth .u64)).init =
      writeBytes (stbase a + 16 * k + 8) v.m 8 (writeBytes (stbase a + 16 * k) v.p 8
        (view a (layout.space a.m) mw.mem g.init)) := by
    rw [vw2, vw1]
    rfl
  refine ⟨rfl, ⟨h.toLB.keep (fun q hq => keep q (List.mem_append_left _ hq))
    c2 (by rw [so2, so1, ok3, ok2, ok1, h.ok]), h.lt, h.hb, kl, h.len,
    (keep 158 (by decide)).trans h.ctr, (keep 53 (by decide)).trans h.score, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.rows, ?_⟩⟩
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [s161]
    exact congrArg w (by omega)
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [s162]
    exact congrArg w (by omega)
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [s155, adv, out]
    rfl
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [s156, adv, out]
    rfl
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [s157, adv, out]
    rfl
  · rw [hview]
    exact masks_keep h.masks (by omega)
  · rw [adv, hview]
    dsimp only
    rw [hr']
    exact pl'

theorem LB.upd {a : Call} {env : SEnv} {mw : World} {g : Gh} (h : LB a env mw g) {k : Nat} (hk : k ∉ lbKept)
    (v : W) : LB a (X86_64CallLinkSem.updateSlot env k v) mw g :=
  h.keep (fun q hq => by
    have hne : (q == k) = false := beq_eq_false_iff_ne.mpr fun e => hk (e ▸ hq)
    rw [upd_apply, hne]
    rfl) h.mem h.ok

/-- A loop in a statement list, by an invariant over its iteration count. -/
theorem el_loop_inv {a : Call} {sp : Nat} {cnt it : Nat} {body : SWBreakStmt} {rest : List SWBreakStmt}
    {env : SEnv} {mw : World} {g : Gh} (Inv : Nat → SEnv → World → Gh → Prop) {N : Nat}
    (hN : (env cnt).toNat = N)
    (hstep : ∀ k e m g0, k < N → Inv k e m g0 →
      (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .cont ∧
        Inv (k+1) (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).1
          (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.1
          (stepG (evalG a sp body) it (BitVec.ofNat 64 k) e m g0).2.2.2)
    (h0 : Inv 0 (X86_64CallLinkSem.updateSlot env it 0#64) mw g)
    (P : SEnv × World × LoopCtrl × Gh → Prop)
    (hP : ∀ e m g0, Inv N e m g0 → P (evalListG a sp rest e m g0)) :
    P (evalListG a sp (.forLoop cnt it body :: rest) env mw g) := by
  rw [el_loop]
  exact hP _ _ _ (loop_inv Inv hN hstep h0)

/-! ### Text bytes: loop 9 -/

/-- What one text byte leaves behind. -/
def LngOut (a : Call) (j : Nat) (r : SEnv × World × LoopCtrl × Gh) : Prop :=
  r.2.2.1 = .cont ∧ CallMem a r.2.1.mem ∧ r.2.2.2.ok = true ∧ r.1 53 = w (D a.x (a.y.take (j+1))) ∧
    Masks a (view a (layout.space a.m) r.2.1.mem r.2.2.2.init) ∧
    ∃ rs, Rows (a.y.take (j+1)) [] rs a.x ∧ Planes a (view a (layout.space a.m) r.2.1.mem r.2.2.2.init) rs

set_option maxHeartbeats 4000000 in
/-- The top word, the score probe and the plane stores. -/
theorem top_out {a : Call} (hv : valid layout a = true) {j : Nat} {b : UInt8} {rs : List Block}
    {e1 : SEnv} {w1 : World} {g1 : Gh} (hi : Inn a j b rs (words a - 1) e1 w1 g1) :
    LngOut a j (evalListG a (layout.space a.m)
      [.load .ram .u64 188 28 161, .load .ram .u64 189 97 162, .binOp .add 190 162 10,
        .load .ram .u64 191 97 190, .binOp .bor 192 188 191, .binOp .band 193 188 189,
        .binOp .add 194 193 189, .binOp .add 195 194 155, .binOp .bxor 196 195 189, .binOp .bor 197 196 188,
        .binOp .bor 198 197 189, .binOp .bxor 199 198 18, .binOp .bor 200 191 199, .binOp .band 201 189 197,
        .binOp .shr 202 200 38, .binOp .band 203 202 5, .binOp .shr 204 201 38, .binOp .band 205 204 5,
        .binOp .add 53 53 203, .binOp .sub 53 53 205, .binOp .shl 206 200 5, .binOp .bor 207 206 156,
        .binOp .shl 208 201 5, .binOp .bor 209 208 157, .binOp .bor 210 192 207, .binOp .bxor 211 210 18,
        .binOp .bor 212 209 211, .binOp .band 213 207 192, .store .ram .u64 97 162 212,
        .store .ram .u64 97 190 213] e1 w1 g1) := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hw : words a = (a.m + 63) / 64 := rfl
  have m129 := three_m hi.three
  have hsp : layout.space a.m = 2048 + 40 * a.m := rfl
  have three := hi.three
  generalize hk : words a - 1 = k at hi
  have len := hi.len
  obtain ⟨fits, room⟩ := offsets (b := b) (show k + 1 ≤ words a by omega)
  have mem : b ∈ a.y := List.mem_of_getElem? hi.hb
  have rk : k < rs.length := by rw [len]; omega
  obtain ⟨done, c, hD⟩ : ∃ done c, NobleByteLev.advance b (rs.take k) first = (done, c) :=
    ⟨_, _, rfl⟩
  have dlen : done.length = k := by
    have := advance_length b (rs.take k) first
    rw [hD, List.length_take] at this
    dsimp only at this
    omega
  obtain ⟨r, hr⟩ : ∃ r, rs[k]? = some r := ⟨_, List.getElem?_eq_getElem rk⟩
  have drop : rs.drop k = [r] := by
    rw [List.drop_eq_getElem_cons rk, List.drop_eq_nil_of_le (by omega)]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem rk).symm.trans hr)
  have whole : rs = rs.take k ++ [r] := by rw [← drop, List.take_append_drop]
  have pl := hi.planes
  rw [hD, drop] at pl
  dsimp only at pl
  obtain ⟨x0, pad0, lp, lm⟩ := pl.2 k r (by rw [← dlen]; exact mid_at)
  have cin := hi.cin
  have cp := hi.cp
  have cm := hi.cm
  rw [hD] at cin cp cm
  dsimp only at cin cp cm
  -- the model
  have mk : mask r b = eqw a k b := mask_congr x0 pad0 b
  have lk : r.x.length = a.m - 64 * k := by
    rw [x0]; unfold block; rw [List.length_take, List.length_drop, hx]; omega
  have out : (update r c b).2 = bits (horizontal r.v (eqw a k b) c.m) ((a.m - 1) % 64) := by
    by_cases full : a.m - 64 * k = 64
    · rw [update_full r c b (by omega), mk, show (a.m - 1) % 64 = 63 by omega] <;> rfl
    · rw [update_part r c b (a.m - 64 * k - 1) (by omega) (by omega) pad0, mk,
        show (a.m - 1) % 64 = a.m - 64 * k - 1 by omega] <;> rfl
  have hr' : (update r c b).1 =
      ⟨r.x, 0, vertical r.v (horizontal r.v (eqw a k b) c.m) (eqw a k b) c 0⟩ := by
    rw [update_fst, mk, pad0]
  have adv : NobleByteLev.advance b rs first = (done ++ [(update r c b).1], (update r c b).2) := by
    rw [congrArg (fun l => NobleByteLev.advance b l first) whole, advance_snoc, hD]
  have model := model_end hi.rows hi.hb
  rw [adv] at model
  dsimp only at model
  rw [out, hr'] at model
  -- the loads and stores
  let hz := horizontal r.v (eqw a k b) c.m
  let v := vertical r.v hz (eqw a k b) c 0
  let ga := g1.load a (layout.space a.m) .ram (a.base + w (8 * (b.toNat * words a + k)))
    (LoadWidth.byteWidth .u64)
  let gb := ga.load a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k)) (LoadWidth.byteWidth .u64)
  let gc := gb.load a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k + 8)) (LoadWidth.byteWidth .u64)
  let gd := gc.store a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k)) (StoreWidth.byteWidth .u64)
  let m1 := writeStoreWidth w1.mem (a.base + w (stbase a + 16 * k)) .u64 v.p
  obtain ⟨le, ok1⟩ := ld_step (g := g1) hv (hi.masks b mem k (by omega))
  obtain ⟨lpp, ok2⟩ := ld_step (g := ga) hv lp
  obtain ⟨lmm, ok3⟩ := ld_step (g := gb) hv lm
  obtain ⟨vw1, so1, c1⟩ := st_step (g := gc) hv (off := stbase a + 16 * k) (by omega) v.p hi.mem
  obtain ⟨vw2, so2, c2⟩ := st_step (g := gd) hv (off := stbase a + 16 * k + 8) (by omega) v.m c1
  have hview : view a (layout.space a.m) (writeStoreWidth m1 (a.base + w (stbase a + 16 * k + 8)) .u64 v.m)
      (gd.store a (layout.space a.m) .ram (a.base + w (stbase a + 16 * k + 8)) (StoreWidth.byteWidth .u64)).init =
      writeBytes (stbase a + 16 * k + 8) v.m 8 (writeBytes (stbase a + 16 * k) v.p 8
        (view a (layout.space a.m) w1.mem g1.init)) := by
    rw [vw2, vw1]
    rfl
  have sz : stbase a + 16 * done.length + 16 ≤ (view a (layout.space a.m) w1.mem g1.init).size := by
    rw [view_size, dlen, hsp]; exact room
  have pl' := planes_step pl (r' := ⟨r.x, 0, v⟩) rfl pad0.symm sz
  rw [dlen, List.append_nil] at pl'
  have h28 : e1 28 = a.base := hi.fix.get (k := 28) (by decide)
  have h5 : e1 5 = 1#64 := hi.fix.get (k := 5) (by decide)
  have h10 : e1 10 = 8#64 := hi.fix.get (k := 10) (by decide)
  have h18 : e1 18 = 0xffffffffffffffff#64 := hi.fix.get (k := 18) (by decide)
  have tp : ((a.m - 1) % 64) < 64 := Nat.mod_lt _ (by decide)
  have tmod : (a.m - 1) % 64 % 18446744073709551616 % 64 = (a.m - 1) % 64 := by omega
  have a0 : a.base + w (stbase a) + w (16 * k) = a.base + w (stbase a + 16 * k) := addr_cat _ _ _
  have a1 : a.base + w (stbase a) + (w (16 * k) + 8#64) = a.base + w (stbase a + 16 * k + 8) :=
    addr_m _ _ _
  run_src
  simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, h28, h5, h10, h18,
    hi.st, hi.row, hi.off, cin, cp, cm, hi.top, hi.score]
  simp only [evalScalarBinOp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, a0, a1]
  simp only [le, lpp, lmm]
  simp only [w1p, w1m]
  simp only [xcp, xcm, tmod, src_probe _ tp]
  unfold LngOut
  refine ⟨rfl, c2, by rw [so2, so1, ok3, ok2, ok1, hi.ok], model.2, ?_, _, model.1, ?_⟩
  · rw [hview]
    exact masks_keep hi.masks (by omega)
  · rw [hview]
    exact pl'

set_option maxHeartbeats 4000000 in
/-- One text byte: setup, the words below the top, then the top word. -/
theorem lng_body {a : Call} (hv : valid layout a = true) {j : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hj : j < a.n) (h : Lng a j env mw g) : LngOut a j (evalG a (layout.space a.m) loop9 env mw g) := by
  have hW := words_small hv
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by
    obtain ⟨-, hy, -, -⟩ := valid_extent hv; omega)⟩
  have b256 := b.toNat_lt
  obtain ⟨rs, rows, pl⟩ := h.rows
  obtain ⟨ha, hin, hgb⟩ := yptr_byte hv hb
  obtain ⟨hld, ok0⟩ := ld_byte (L := layout) hv h.mem g hin
  have hget : a.input[a.yo + j] = b := by
    rw [Array.getElem?_eq_getElem hin] at hgb
    exact Option.some.inj hgb
  have h27 : env 27 = a.yptr := h.fix.get (k := 27) (by decide)
  have h4 : env 4 = 0#64 := h.fix.get (k := 4) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  have ok1 : (g.load a (layout.space a.m) .ram (env 27 + env 158) (LoadWidth.byteWidth .u8)).ok = true := by
    rw [h27, h.ctr, ha, ok0, h.ok]
  have lb1 : LB a env mw (g.load a (layout.space a.m) .ram (env 27 + env 158) (LoadWidth.byteWidth .u8)) :=
    h.toLB.keep (fun _ _ => rfl) h.mem ok1
  rw [← evalListG_single]
  unfold loop9
  run_src
  refine el_loop_inv (Inn a j b rs) (N := words a - 1) ?_ (fun k e m g0 hk hp => inn_step hv (by omega) hp)
    ?_ (LngOut a j) (fun e m g0 hi => top_out hv hi)
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h.wm]
    exact toNat_w (by omega)
  · refine ⟨?_, by omega, hb, by have := h.three; omega, pl.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.masks,
      rows, pl⟩
    · exact (((((((lb1.upd (k := 159) (by decide) _).upd (k := 160) (by decide) _).upd (k := 161)
        (by decide) _).upd (k := 162) (by decide) _).upd (k := 155) (by decide) _).upd (k := 156)
        (by decide) _).upd (k := 157) (by decide) _).upd (k := 163) (by decide) _
    all_goals simp only [upd_apply, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      h.ctr, h.score, h27, h4, h5, h.w8, ha, hld, hget]
    all_goals first | rfl | simp only [evalScalarBinOp, byteW_w, mul_byte b256 hW]

theorem lng_step {a : Call} (hv : valid layout a = true) {j : Nat} {env : SEnv} {mw : World} {g : Gh}
    (hj : j < a.n) (h : Lng a j env mw g) :
    let r := stepG (evalG a (layout.space a.m) loop9) 158 (BitVec.ofNat 64 j) env mw g
    r.2.2.1 = .cont ∧ Lng a (j+1) r.1 r.2.1 r.2.2.2 := by
  obtain ⟨hc, hm, hok, h53, hmasks, rs, rows, pl⟩ := lng_body hv hj h
  have keep := keeps_upd (a := a) (sp := layout.space a.m) (body := loop9) lbKept (by decide) (it := 158)
    (by decide) (BitVec.ofNat 64 j + 1#64) env mw g
  intro r
  rw [show r = _ from stepG_cont_eq hc]
  dsimp only
  refine ⟨rfl, h.toLB.keep keep hm hok, ?_, ?_, hmasks, rs, rows, pl⟩
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte, w_succ_bv]
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact h53

/-- Three or more pattern words: the score after every text byte. -/
theorem branch9_run {a : Call} (hv : valid layout a = true) {env : SEnv} {mw : World} {g : Gh}
    (h : SMulti a env mw g) (hw : 3 ≤ words a) :
    (evalG a (layout.space a.m) branch9 env mw g).2.2.1 = .cont ∧
      (evalG a (layout.space a.m) branch9 env mw g).1 53 = w (D a.x a.y) ∧
      (evalG a (layout.space a.m) branch9 env mw g).2.2.2.ok = true := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have hn := n_small hv
  have hW := words_small hv
  have h3 : env 3 = w a.n := h.fix.get (k := 3) (by decide)
  have h4 : env 4 = 0#64 := h.fix.get (k := 4) (by decide)
  have h5 : env 5 = 1#64 := h.fix.get (k := 5) (by decide)
  have h7 : env 7 = 3#64 := h.fix.get (k := 7) (by decide)
  rw [← evalListG_single]
  unfold branch9
  run_src
  refine el_loop_inv (Lng a) (N := a.n) ?_ (fun k e m g0 hk hp => lng_step hv hk hp) ?_
    (fun r => r.2.2.1 = .cont ∧ r.1 53 = w (D a.x a.y) ∧ r.2.2.2.ok = true) ?_
  · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h3]
    exact toNat_w (by omega)
  · refine ⟨⟨(((((h.toBase.upd (k := 153) rfl _).upd (k := 154) rfl _).upd (k := 155) rfl _).upd (k := 156)
        rfl _).upd (k := 157) rfl _).upd (k := 158) rfl _, hw, ?_, ?_, ?_⟩, ?_, ?_, h.masks, start a.x,
      rows_start a.x, h.planes⟩
    · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      exact h.st
    · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h.ws, h5, evalScalarBinOp]
      exact sub_one_w (by omega) (by omega)
    · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h.ws, h7, evalScalarBinOp,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      exact shl3_w (by omega)
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
    · simp only [upd_apply, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h.score]
      rw [show a.y.take 0 = [] from rfl, D_nil, hx]
  · intro e m g0 hd
    rw [el_nil]
    refine ⟨rfl, ?_, hd.ok⟩
    show e 53 = _
    rw [hd.score, List.take_of_length_le (by omega)]

end NobleByteLev.Myers.Reg
