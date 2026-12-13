import NobleRegMyersFrame

/-!
Two pattern words (65 ≤ m ≤ 128) in the regalloc build: 0x3e6 .. 0x875. One
run of thirteen fragments handles a text byte: word 0 with the incoming edge
`first`, word 1 with word 0's add carry and bit 63 of its horizontal planes,
the score probe at bit `(m-1) % 64` of word 1, and the four plane stores.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### The loop -/

/-- At 0x3f4 after `j` text bytes. -/
private structure Dbl (a : Call) (j : Nat) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x3f4
  two : words a = 2
  le : j ≤ a.n
  ctr : s.r .r11 = w j
  yb : Has s 96 a.yptr
  base : Has s 24 a.base
  top : Has s 112 (w ((a.m - 1) % 64))
  st : s.r .r9 = a.base + w (stbase a)
  score : Has s 72 (w (D a.x (a.y.take j)))
  masks : Masks a s.scratch
  rows : ∃ r0 r1, Rows (a.y.take j) [] [r0, r1] a.x ∧ Planes a s.scratch [r0, r1]

private theorem dbl_start {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Multi a s)
    (hw : words a = 2) : ∃ t, Path layout a 2 s t ∧ Dbl a 0 t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have ob : evalCond .ne (flagsOfSub (s.slot 32) 0x2#64) = false := by rw [h.ws.val, hw]; decide
  obtain ⟨t, p, pc, ok, live, r11, regs, keep, scr⟩ :=
    run_double h.bp h.sp h.ok h.live h.pc h.ws.isSome ob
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
  have sc : Has t 72 (w (D a.x (a.y.take 0))) := by
    rw [show a.y.take 0 = [] from rfl, D_nil, hx]; exact h.score.run keep
  refine ⟨t, p, ⟨h.toFrame.run ok live regs keep (by rw [scr]), pc, hw, Nat.zero_le _, r11,
    h.yb.run keep, h.base.run keep, h.top.run keep, (regs .r9 (by decide)).trans h.st, sc,
    by rw [scr]; exact h.masks, r0, r1, st, by rw [scr]; exact pl⟩⟩

private theorem dbl_end {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Dbl a j s)
    (done : a.n ≤ j) : ∃ t, Path layout a 2 s t ∧ Done a t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  have ob : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 88)) = true := by
    rw [h.ctr, h.n.val, uge_w (by have := n_small hv; have := h.le; omega)
      (by have := n_small hv; omega)]
    simp [done]
  obtain ⟨t, p, pc, ok, live, -, regs, -, keep, scr⟩ :=
    run_dbEnd h.bp h.sp h.ok h.live h.pc h.n.isSome ob
  have sc := h.score.run keep
  rw [List.take_of_length_le (show a.y.length ≤ j by omega)] at sc
  exact ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, sc⟩

/-- One text byte over both words: thirteen fragments from 0x3f4 back to 0x3f4. -/
private theorem dbl_step {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Dbl a j s)
    (lt : j < a.n) : ∃ t, Path layout a 13 s t ∧ Dbl a (j+1) t := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  obtain ⟨lo, hi⟩ := two_m h.two
  have sb : stbase a = 4096 := by unfold stbase; rw [h.two]
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have mem : b ∈ a.y := List.mem_of_getElem? hb
  have b256 := b.toNat_lt
  obtain ⟨r0, r1, rows, pl⟩ := h.rows
  obtain ⟨x0, pad0, P0, M0⟩ := pl.2 0 r0 rfl
  obtain ⟨x1, pad1, P1, M1⟩ := pl.2 1 r1 rfl
  have e0 : loadBytes s.scratch (16 * b.toNat) 8 = some (eqw a 0 b) := by
    have e := h.masks b mem 0 (by rw [h.two]; omega)
    rw [h.two, show 8 * (b.toNat * 2 + 0) = 16 * b.toNat by omega] at e
    exact e
  have e1 : loadBytes s.scratch (16 * b.toNat + 8) 8 = some (eqw a 1 b) := by
    have e := h.masks b mem 1 (by rw [h.two]; omega)
    rw [h.two, show 8 * (b.toNat * 2 + 1) = 16 * b.toNat + 8 by omega] at e
    exact e
  have room : stbase a + 32 ≤ layout.space a.m := by rw [sb, layout_space]; omega
  have at' : ∀ k, s.r .r9 + BitVec.ofNat 64 k = a.base + w (stbase a + k) := fun k => by
    rw [h.st, addr_native]
  have ld0 : loadHeap a s ((s.slot 96) + (s.r .r11)) true = some (byteW b) := by
    rw [h.yb.val, h.ctr]; exact readY hv s hb
  have ld1 : loadHeap a s ((s.slot 24) + (evalShiftOp .shl (byteW b) 4)) false = some (eqw a 0 b) := by
    rw [h.base.val, shl4, readScratch hv s (by simp; omega)]; exact e0
  have ld2 : loadHeap a s ((s.slot 24) + ((evalShiftOp .shl (byteW b) 4) + 0x8#64)) false =
      some (eqw a 1 b) := by
    rw [h.base.val, shl4, show (0x8#64 : W) = w 8 from rfl, w_add,
      readScratch hv s (by simp; omega)]
    exact e1
  have ld3 : loadHeap a s (s.r .r9) false = some r0.v.p := by
    rw [h.st, readScratch hv s (by simp only [layout_space] at room ⊢; omega)]
    simpa using P0
  have ld4 : loadHeap a s ((s.r .r9) + 0x8#64) false = some r0.v.m := by
    rw [at', readScratch hv s (by simp only [layout_space] at room ⊢; omega)]
    simpa using M0
  have ld5 : loadHeap a s ((s.r .r9) + 0x10#64) false = some r1.v.p := by
    rw [at', readScratch hv s (by simp only [layout_space] at room ⊢; omega)]
    simpa using P1
  have ld6 : loadHeap a s ((s.r .r9) + 0x18#64) false = some r1.v.m := by
    rw [at', readScratch hv s (by simp only [layout_space] at room ⊢; omega)]
    have := M1
    rwa [show stbase a + 16 * 1 + 8 = stbase a + 24 by omega] at this
  have ob : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 88)) = false := by
    rw [h.ctr, h.n.val, uge_w (by have := n_small hv; omega) (by have := n_small hv; omega)]
    simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, -, -, -, -, r11, -, -, -, -, regs, s120, -, -, -, -, keep, scr⟩ :=
    run_dbStep hv h.size h.bp h.sp h.ok h.live h.pc h.n.isSome h.yb.isSome h.base.isSome
      h.top.isSome h.score.isSome ld0 ld1 ld2 ld3 ld4 ld5 ld6 h.st (by omega) (at' 8) (by omega)
      (at' 16) (by omega) (at' 24) (by omega) ob
  have model := model2 hx lo hi rows hb x0 pad0 x1 pad1
  rw [carry0 r0.v (eqw a 0 b), h1m r1.v (eqw a 1 b), h1p r1.v (eqw a 1 b)] at s120
  rw [carry0 r0.v (eqw a 0 b), h1m r1.v (eqw a 1 b), h1p r1.v (eqw a 1 b), h0m r0.v (eqw a 0 b),
    h0p r0.v (eqw a 0 b)] at scr
  rw [shr63 (horizontal r0.v (eqw a 0 b) false).m, shr63 (horizontal r0.v (eqw a 0 b) false).p,
    v0p r0.v, v0m r0.v, v1p r1.v, v1m r1.v] at scr
  rw [h.top.val, probe _ (by omega), probe _ (by omega), h.score.val] at s120
  have sz : stbase a + 32 ≤ s.scratch.size := by rw [h.size]; exact room
  obtain ⟨q0, q1, q2, q3⟩ := put4 (o := stbase a)
    (P0 := (vertical r0.v (horizontal r0.v (eqw a 0 b) false) (eqw a 0 b) first 0).p)
    (M0 := (vertical r0.v (horizontal r0.v (eqw a 0 b) false) (eqw a 0 b) first 0).m)
    (P1 := (vertical r1.v
        (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
        (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0).p)
    (M1 := (vertical r1.v
        (horizontal r1.v (eqw a 1 b) ((horizontal r0.v (eqw a 0 b) false).m.getLsbD 63))
        (eqw a 1 b) (bits (horizontal r0.v (eqw a 0 b) false) 63) 0).m) sz
  refine ⟨t, p, ⟨h.toFrame.run ok live regs keep (by rw [scr]; simp only [writeBytes_size]), pc,
    h.two, by omega, by rw [r11, h.ctr, w_succ], h.yb.run keep, h.base.run keep, h.top.run keep,
    (regs .r9 (by decide)).trans h.st, ?_, ?_, ⟨_, _, model.1, ?_⟩⟩⟩
  · show t.stack 120 = _
    rw [s120, ← model.2]
  · intro c cm k hk
    have hc := c.toNat_lt
    have e := h.masks c cm k hk
    rw [h.two] at hk e ⊢
    rw [scr, below4 (by rw [sb]; omega)]
    exact e
  · refine ⟨by rw [h.two]; rfl, ?_⟩
    intro k r hk
    rcases k with _ | _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨x0, rfl, by rw [scr]; exact q0, by rw [scr]; exact q1⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨x1, rfl, by rw [scr]; exact q2,
        by rw [scr, show stbase a + 16 * 1 + 8 = stbase a + 24 by omega]; exact q3⟩
    · simp at hk

private theorem dbl_run {a : Call} (hv : valid layout a = true) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Dbl a j s →
      ∃ t, Path layout a (13 * r + 2) s t ∧ Done a t
  | 0, j, s, hr, h => by
    obtain ⟨t, p, d⟩ := dbl_end hv h (by omega)
    exact ⟨t, p.mono (by omega), d⟩
  | r+1, j, s, hr, h => by
    obtain ⟨t, p, h'⟩ := dbl_step hv h (by omega)
    obtain ⟨u, q, d⟩ := dbl_run hv r (j+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), d⟩

/-- Two pattern words: from the plane setup cut to the score handoff. -/
theorem double_run {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Multi a s)
    (hw : words a = 2) : ∃ t, Path layout a (14 * a.n + 8) s t ∧ Done a t := by
  obtain ⟨s1, p1, h1⟩ := dbl_start hv h hw
  obtain ⟨t, p2, d⟩ := dbl_run hv (a.n - 0) 0 s1 rfl h1
  exact ⟨t, (p1.cat p2).mono (by omega), d⟩

end NobleByteLev.Myers.Reg
