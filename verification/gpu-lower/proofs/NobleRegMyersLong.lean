import NobleRegMyersFrame

/-!
Three or more pattern words (m ≥ 129) in the regalloc build: 0x3e6 .. 0x875.
For each text byte, 0x5fc selects the table row and resets the edge slots;
one run per word below the top handles that word with the add carry and the
shifted-in edge bits in stack slots; the run for the top word also probes the
score at bit `(m-1) % 64` and counts the byte.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

private theorem sub_one {n : Nat} (h1 : 1 ≤ n) (hn : n < 2^64) : w n - 0x1#64 = w (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_w hn, show (0x1#64 : W).toNat = 1 from rfl, toNat_w (by omega)]
  omega

/-! ### The kept part of the state -/

private structure LB (a : Call) (s : Cpu) : Prop extends Frame a s where
  three : 3 ≤ words a
  yb : Has s 96 a.yptr
  base : Has s 24 a.base
  top : Has s 112 (w ((a.m - 1) % 64))
  w8 : Has s 120 (w (8 * words a))
  wm : Has s 80 (w (words a - 1))
  st : s.r .r9 = a.base + w (stbase a)

private theorem LB.run {a : Call} {s t : Cpu} {R : List Gpr} {K : List Nat} (h : LB a s)
    (ok : t.ok = true) (live : t.returned = none) (regs : ∀ r, r ∉ R → t.r r = s.r r)
    (keep : ∀ k, k % 8 = 0 → k ≤ layout.frame → k ∉ K → t.stack k = s.stack k)
    (scr : t.scratch.size = s.scratch.size)
    (hR : Gpr.rsp ∉ R ∧ Gpr.rbp ∉ R ∧ Gpr.r9 ∉ R := by decide)
    (hK : ∀ k ∈ K, 48 < k ∧ k ≠ 136 ∧ k ≠ 144 ∧ k ≠ 72 ∧ k ≠ 160 ∧ k ≠ 168 ∧ k ≠ 128 := by
      decide) : LB a t where
  toFrame := h.toFrame.run ok live regs keep scr ⟨hR.1, hR.2.1⟩
    (fun k hk => ⟨(hK k hk).1, (hK k hk).2.1⟩)
  three := h.three
  yb := h.yb.run keep (hK := fun hm => (hK _ hm).2.2.1 rfl)
  base := h.base.run keep (hK := fun hm => (hK _ hm).2.2.2.1 rfl)
  top := h.top.run keep (hK := fun hm => (hK _ hm).2.2.2.2.1 rfl)
  w8 := h.w8.run keep (hK := fun hm => (hK _ hm).2.2.2.2.2.1 rfl)
  wm := h.wm.run keep (hK := fun hm => (hK _ hm).2.2.2.2.2.2 rfl)
  st := (regs .r9 hR.2.2).trans h.st

/-- At 0x5fc after `j` text bytes. -/
private structure Lng (a : Call) (j : Nat) (s : Cpu) : Prop extends LB a s where
  pc : s.pc = 0x5fc
  le : j ≤ a.n
  ctr : Has s 104 (w j)
  score : Has s 72 (w (D a.x (a.y.take j)))
  masks : Masks a s.scratch
  rows : ∃ rs, Rows (a.y.take j) [] rs a.x ∧ Planes a s.scratch rs

/-- At 0x643 in text byte `j` (= `b`) before word `k`. -/
private structure Inn (a : Call) (j k : Nat) (b : UInt8) (rs : List Block) (s : Cpu) : Prop
    extends LB a s where
  pc : s.pc = 0x643
  lt : j < a.n
  hb : a.y[j]? = some b
  kw : k < words a
  len : rs.length = words a
  ctr : Has s 104 (w j)
  score : Has s 72 (w (D a.x (a.y.take j)))
  kc : s.r .r11 = w k
  row : s.r .r13 = w (8 * (b.toNat * words a + k))
  off : s.r .r10 = w (16 * k)
  cin : Has s 32 (w (NobleByteLev.advance b (rs.take k) first).2.m.toNat)
  cp : Has s 40 (w (NobleByteLev.advance b (rs.take k) first).2.p.toNat)
  cm : Has s 48 (w (NobleByteLev.advance b (rs.take k) first).2.m.toNat)
  masks : Masks a s.scratch
  rows : Rows (a.y.take j) [] rs a.x
  planes : Planes a s.scratch ((NobleByteLev.advance b (rs.take k) first).1 ++ rs.drop k)

/-! ### Entry (0x3e6 taken) and exit (0x5fc taken) -/

private theorem lng_start {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Multi a s)
    (hw : 3 ≤ words a) : ∃ t, Path layout a 2 s t ∧ Lng a 0 t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hW := words_small hv
  have ob : evalCond .ne (flagsOfSub (s.slot 32) 0x2#64) = true := by
    rw [h.ws.val, ne_w (by omega) (by decide)]; simpa using (show words a ≠ 2 by omega)
  obtain ⟨t, p, pc, ok, live, -, regs, s152, -, -, -, s168, s128, keep, scr⟩ :=
    run_long h.bp h.sp h.ok h.live h.pc h.ws.isSome ob
  have sc : Has t 72 (w (D a.x (a.y.take 0))) := by
    rw [show a.y.take 0 = [] from rfl, D_nil, hx]; exact h.score.run keep
  refine ⟨t, p, ⟨⟨h.toFrame.run ok live regs keep (by rw [scr]), hw, h.yb.run keep, h.base.run keep,
    h.top.run keep, ?_, ?_, (regs .r9 (by decide)).trans h.st⟩, pc, Nat.zero_le _,
    by show t.stack 152 = _; rw [s152], sc, by rw [scr]; exact h.masks,
    ⟨start a.x, rows_start a.x, by rw [scr]; exact h.planes⟩⟩⟩
  · show t.stack 168 = _
    rw [s168, h.ws.val, shl_w (by decide) (by omega)]
    congr 2
    omega
  · show t.stack 128 = _
    rw [s128, h.ws.val, sub_one (by omega) (by omega)]

private theorem lng_end {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Lng a j s)
    (done : a.n ≤ j) : ∃ t, Path layout a 1 s t ∧ Done a t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  have nl := n_small hv
  have ob : evalCond .uge (flagsOfSub (s.slot 104) (s.slot 88)) = true := by
    rw [h.ctr.val, h.n.val, uge_w (by have := h.le; omega) (by omega)]
    simp [done]
  obtain ⟨t, p, pc, ok, live, -, -, regs, -, keep, scr⟩ :=
    run_rowEnd h.bp h.sp h.ok h.live h.pc h.ctr.isSome h.n.isSome ob
  have sc := h.score.run keep
  rw [List.take_of_length_le (show a.y.length ≤ j by omega)] at sc
  exact ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, sc⟩

/-! ### Row setup (0x5fc fall through) -/

private theorem row_start {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Lng a j s)
    (lt : j < a.n) : ∃ b rs t, Path layout a 2 s t ∧ Inn a j 0 b rs t := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have nl := n_small hv
  have hW := words_small hv
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨rs, rows, pl⟩ := h.rows
  have ld : loadHeap a s ((s.slot 96) + (s.slot 104)) true = some (byteW b) := by
    rw [h.yb.val, h.ctr.val]; exact readY hv s hb
  have ob : evalCond .uge (flagsOfSub (s.slot 104) (s.slot 88)) = false := by
    rw [h.ctr.val, h.n.val, uge_w (by omega) (by omega)]
    simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, -, -, r10, r11, r13, regs, s96, s88, s80, keep, scr⟩ :=
    run_rowStart h.bp h.sp h.ok h.live h.pc h.ctr.isSome h.n.isSome h.yb.isSome h.w8.isSome ld ob
  refine ⟨b, rs, t, p, ⟨h.toLB.run ok live regs keep (by rw [scr]), pc, lt, hb,
    by have := h.three; omega, pl.1, h.ctr.run keep, h.score.run keep, r11, ?_, r10,
    by show t.stack 80 = _; rw [s80]; rfl, by show t.stack 88 = _; rw [s88]; rfl,
    by show t.stack 96 = _; rw [s96]; rfl, by rw [scr]; exact h.masks, rows, by rw [scr]; exact pl⟩⟩
  rw [r13, h.w8.val, byteW_w, mul_byte b.toNat_lt hW]

/-! ### One word below the top -/

/-- One word below the top: eight fragments from 0x643 back to 0x643. -/
private theorem in_step {a : Call} {j k : Nat} {b : UInt8} {rs : List Block} {s : Cpu}
    (hv : valid layout a = true) (h : Inn a j k b rs s) (kl : k + 1 < words a) :
    ∃ t, Path layout a 8 s t ∧ Inn a j (k+1) b rs t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hw : words a = (a.m + 63) / 64 := rfl
  have hW := words_small hv
  obtain ⟨fits, room⟩ := offsets (b := b) (show k + 1 ≤ words a by omega)
  have mem : b ∈ a.y := List.mem_of_getElem? h.hb
  have rk : k < rs.length := by rw [h.len]; omega
  obtain ⟨done, c, hD⟩ : ∃ done c, NobleByteLev.advance b (rs.take k) first = (done, c) :=
    ⟨_, _, rfl⟩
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
  have e := h.masks b mem k h.kw
  have cin := h.cin
  have cp := h.cp
  have cm := h.cm
  rw [hD] at cin cp cm
  dsimp only at cin cp cm
  have ld0 : loadHeap a s ((s.slot 24) + (s.r .r13)) false =
      some (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) := by
    rw [h.base.val, h.row, readScratch hv s (by simp; omega)]; exact e
  have at0 : (s.r .r9) + (s.r .r10) = a.base + w (stbase a + 16 * k) := by
    rw [h.st, h.off, addr_cat]
  have at1 : (s.r .r9) + ((s.r .r10) + 0x8#64) = a.base + w (stbase a + 16 * k + 8) := by
    rw [h.st, h.off, addr_m]
  have ld1 : loadHeap a s ((s.r .r9) + (s.r .r10)) false = some r.v.p := by
    rw [at0, readScratch hv s (by simp; omega)]; exact lp
  have ld2 : loadHeap a s ((s.r .r9) + ((s.r .r10) + 0x8#64)) false = some r.v.m := by
    rw [at1, readScratch hv s (by simp; omega)]; exact lm
  have ob : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 80)) = false := by
    rw [h.kc, h.wm.val, uge_w (by omega) (by omega)]; simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, -, -, -, r10, r11, -, r13, -, -, regs, s96, s88, -, -, s80, -, -,
      keep, scr⟩ :=
    run_inner hv h.size h.bp h.sp h.ok h.live h.pc h.wm.isSome h.base.isSome cin.isSome cp.isSome
      cm.isSome ld0 ld1 ld2 at0 (by simp; omega) at1 (by simp; omega) ob
  have ceq : s.slot 32 = w c.m.toNat := cin.val
  rw [ceq, h1m r.v, h1p r.v, cp.val, cm.val, v1p r.v, v1m r.v] at scr
  rw [ceq, carry_in r.v] at s80
  rw [ceq, h1p r.v, shr63] at s88
  rw [ceq, h1m r.v, shr63] at s96
  have mk : mask r b = mask ⟨block a k, 0, ⟨0, 0⟩⟩ b := mask_congr x0 pad0 b
  have l64 : r.x.length = 64 := by
    rw [x0]; unfold block; rw [List.length_take, List.length_drop, hx]; omega
  have out : (update r c b).2 = bits (horizontal r.v (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c.m) 63 := by
    rw [update_full r c b l64, mk] <;> rfl
  have hr' : (update r c b).1 = ⟨r.x, 0, vertical r.v (horizontal r.v (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b)
      c.m) (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c 0⟩ := by
    rw [update_fst, mk, pad0]
  have adv : NobleByteLev.advance b (rs.take (k+1)) first =
      (done ++ [(update r c b).1], (update r c b).2) := by
    rw [take, advance_snoc, hD]
  have sz : stbase a + 16 * done.length + 16 ≤ s.scratch.size := by
    rw [h.size, dlen, layout_space]; exact room
  have pl' := planes_step pl (r' := ⟨r.x, 0, vertical r.v (horizontal r.v
    (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c.m) (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c 0⟩) rfl pad0.symm sz
  rw [dlen] at pl'
  refine ⟨t, p, ⟨h.toLB.run ok live regs keep (by rw [scr]; simp only [writeBytes_size]), pc,
    h.lt, h.hb, by omega, h.len, h.ctr.run keep, h.score.run keep, by rw [r11, h.kc, w_succ], ?_,
    ?_, ?_, ?_, ?_, ?_, h.rows, ?_⟩⟩
  · rw [r13, h.row, show (0x8#64 : W) = w 8 from rfl, w_add]
    exact congrArg w (by omega)
  · rw [r10, h.off, show (0x10#64 : W) = w 16 from rfl, w_add]
    exact congrArg w (by omega)
  · show t.stack 80 = _
    rw [s80, adv]
    dsimp only
    rw [out]
    rfl
  · show t.stack 88 = _
    rw [s88, adv]
    dsimp only
    rw [out]
    rfl
  · show t.stack 96 = _
    rw [s96, adv]
    dsimp only
    rw [out]
    rfl
  · rw [scr]
    exact masks_keep h.masks (by omega)
  · rw [adv]
    dsimp only
    rw [hr', scr]
    exact pl'

private theorem in_run {a : Call} {j : Nat} {b : UInt8} {rs : List Block}
    (hv : valid layout a = true) :
    ∀ (r k : Nat) (s : Cpu), words a - 1 - k = r → Inn a j k b rs s →
      ∃ t, Path layout a (8 * r) s t ∧ Inn a j (words a - 1) b rs t
  | 0, k, s, hr, h => by
    have kw := h.kw
    have e : words a - 1 = k := by omega
    rw [e]
    exact ⟨s, (Path.nil s).mono (by omega), h⟩
  | r+1, k, s, hr, h => by
    obtain ⟨t, p, h'⟩ := in_step hv h (by omega)
    obtain ⟨u, q, d⟩ := in_run hv r (k+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), d⟩

/-! ### The top word -/

/-- The top word, the score probe and the next byte: eight fragments to 0x5fc. -/
private theorem top_step {a : Call} {j k : Nat} {b : UInt8} {rs : List Block} {s : Cpu}
    (hv : valid layout a = true) (h : Inn a j k b rs s) (kl : k + 1 = words a) :
    ∃ t, Path layout a 8 s t ∧ Lng a (j+1) t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hw : words a = (a.m + 63) / 64 := rfl
  have m129 := three_m h.three
  have hW := words_small hv
  obtain ⟨fits, room⟩ := offsets (b := b) (show k + 1 ≤ words a by omega)
  have mem : b ∈ a.y := List.mem_of_getElem? h.hb
  have len := h.len
  have rk : k < rs.length := by rw [h.len]; omega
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
  have pl := h.planes
  rw [hD, drop] at pl
  dsimp only at pl
  obtain ⟨x0, pad0, lp, lm⟩ := pl.2 k r (by rw [← dlen]; exact mid_at)
  have e := h.masks b mem k h.kw
  have cin := h.cin
  have cp := h.cp
  have cm := h.cm
  rw [hD] at cin cp cm
  dsimp only at cin cp cm
  have ld0 : loadHeap a s ((s.slot 24) + (s.r .r13)) false =
      some (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) := by
    rw [h.base.val, h.row, readScratch hv s (by simp; omega)]; exact e
  have at0 : (s.r .r9) + (s.r .r10) = a.base + w (stbase a + 16 * k) := by
    rw [h.st, h.off, addr_cat]
  have at1 : (s.r .r9) + ((s.r .r10) + 0x8#64) = a.base + w (stbase a + 16 * k + 8) := by
    rw [h.st, h.off, addr_m]
  have ld1 : loadHeap a s ((s.r .r9) + (s.r .r10)) false = some r.v.p := by
    rw [at0, readScratch hv s (by simp; omega)]; exact lp
  have ld2 : loadHeap a s ((s.r .r9) + ((s.r .r10) + 0x8#64)) false = some r.v.m := by
    rw [at1, readScratch hv s (by simp; omega)]; exact lm
  have ob : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 80)) = true := by
    rw [h.kc, h.wm.val, uge_w (by omega) (by omega)]; simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, -, -, -, -, -, -, -, regs, s152, s120, -, keep, scr⟩ :=
    run_last hv h.size h.bp h.sp h.ok h.live h.pc h.wm.isSome h.base.isSome cin.isSome h.top.isSome
      h.score.isSome cp.isSome cm.isSome h.ctr.isSome ld0 ld1 ld2 at0 (by simp; omega)
      at1 (by simp; omega) ob
  have ceq : s.slot 32 = w c.m.toNat := cin.val
  rw [ceq, h1m r.v, h1p r.v, cp.val, cm.val, v1p r.v, v1m r.v] at scr
  rw [ceq, h1m r.v, h1p r.v, h.top.val, probe _ (by omega), probe _ (by omega), h.score.val] at s120
  -- the model
  have mk : mask r b = mask ⟨block a k, 0, ⟨0, 0⟩⟩ b := mask_congr x0 pad0 b
  have lk : r.x.length = a.m - 64 * k := by
    rw [x0]; unfold block; rw [List.length_take, List.length_drop, hx]; omega
  have out : (update r c b).2 =
      bits (horizontal r.v (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c.m) ((a.m - 1) % 64) := by
    by_cases full : a.m - 64 * k = 64
    · rw [update_full r c b (by omega), mk, show (a.m - 1) % 64 = 63 by omega] <;> rfl
    · rw [update_part r c b (a.m - 64 * k - 1) (by omega) (by omega) pad0, mk,
        show (a.m - 1) % 64 = a.m - 64 * k - 1 by omega] <;> rfl
  have hr' : (update r c b).1 = ⟨r.x, 0, vertical r.v (horizontal r.v (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b)
      c.m) (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c 0⟩ := by
    rw [update_fst, mk, pad0]
  have adv : NobleByteLev.advance b rs first = (done ++ [(update r c b).1], (update r c b).2) := by
    rw [congrArg (fun l => NobleByteLev.advance b l first) whole, advance_snoc, hD]
  have model := model_end h.rows h.hb
  rw [adv] at model
  dsimp only at model
  rw [out, hr'] at model
  have sz : stbase a + 16 * done.length + 16 ≤ s.scratch.size := by
    rw [h.size, dlen, layout_space]; exact room
  have pl' := planes_step pl (r' := ⟨r.x, 0, vertical r.v (horizontal r.v
    (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c.m) (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b) c 0⟩) rfl pad0.symm sz
  rw [dlen, List.append_nil] at pl'
  refine ⟨t, p, ⟨h.toLB.run ok live regs keep (by rw [scr]; simp only [writeBytes_size]), pc, h.lt,
    ?_, ?_, by rw [scr]; exact masks_keep h.masks (by omega), ⟨_, model.1, by rw [scr]; exact pl'⟩⟩⟩
  · show t.stack 152 = _
    rw [s152, h.ctr.val, w_succ]
  · show t.stack 120 = _
    rw [s120, ← model.2]
    rfl

/-! ### Rows and the region -/

private theorem row_step {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Lng a j s)
    (lt : j < a.n) : ∃ t, Path layout a (8 * words a + 2) s t ∧ Lng a (j+1) t := by
  have three := h.three
  obtain ⟨b, rs, s1, p1, h1⟩ := row_start hv h lt
  obtain ⟨s2, p2, h2⟩ := in_run hv (words a - 1 - 0) 0 s1 rfl h1
  obtain ⟨t, p3, h3⟩ := top_step hv h2 (by omega)
  exact ⟨t, ((p1.cat p2).cat p3).mono (by omega), h3⟩

private theorem lng_run {a : Call} (hv : valid layout a = true) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Lng a j s →
      ∃ t, Path layout a ((8 * words a + 2) * r + 1) s t ∧ Done a t
  | 0, j, s, hr, h => by
    obtain ⟨t, p, d⟩ := lng_end hv h (by omega)
    exact ⟨t, p.mono (by omega), d⟩
  | r+1, j, s, hr, h => by
    obtain ⟨t, p, h'⟩ := row_step hv h (by omega)
    obtain ⟨u, q, d⟩ := lng_run hv r (j+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by rw [Nat.mul_succ]; omega), d⟩

theorem long_run {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Multi a s)
    (hw : 3 ≤ words a) : ∃ t, Path layout a ((10 * words a + 10) * a.n + 8) s t ∧ Done a t := by
  obtain ⟨s1, p1, h1⟩ := lng_start hv h hw
  obtain ⟨t, p2, d⟩ := lng_run hv (a.n - 0) 0 s1 rfl h1
  have : (8 * words a + 2) * (a.n - 0) ≤ (10 * words a + 10) * a.n :=
    Nat.mul_le_mul (by omega) (by omega)
  exact ⟨t, (p1.cat p2).mono (by omega), d⟩

end NobleByteLev.Myers.Reg
