import NobleRegMyersFrame

/-!
One pattern word (2 ≤ m ≤ 64) in the regalloc build: 0x1e3 .. 0x875. The
pattern occupies the top `m` bits (pad `64 - m`), the equality word of letter
`b` is the qword at `8·b`, the planes live in `r8` (P) and `r12` (M), and every
text byte runs `update blk first b` of `start x = [seed x pad]`.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Arithmetic in the operand order of the runs -/

private theorem lead_val {m : Nat} (h1 : 2 ≤ m) (h : m ≤ 64) :
    evalShiftOp .shl 0x1#64 (0x40#64 - w m).toNat = 1#64 <<< (64 - m) := by
  have e : (0x40#64 - w m : W) = w (64 - m) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : m < 2^64), Nat.mod_eq_of_lt (by omega : 64 - m < 2^64)]
    omega
  rw [e, toNat_w (by omega)]
  simp only [evalShiftOp]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem shl_cnt (x : W) {i : Nat} (hi : i < 64) : evalShiftOp .shl x (w i).toNat = x <<< i := by
  rw [toNat_w (by omega)]; simp [evalShiftOp, Nat.mod_eq_of_lt hi]

/-- The horizontal planes, in the order the run computes them. -/
private theorem horiz (P M eq : W) :
    M ||| ((P ||| (((P + (eq &&& P)) ^^^ P) ||| eq)) ^^^ 0xffffffffffffffff#64) =
        (horizontal ⟨P, M⟩ eq false).p ∧
    P &&& (((P + (eq &&& P)) ^^^ P) ||| eq) = (horizontal ⟨P, M⟩ eq false).m := by
  simp only [horizontal, inject, xor_lit]
  constructor
  · simp [BitVec.add_comm]
  · simp [BitVec.add_comm]

/-- The next planes, in the order the run computes them. -/
private theorem vert (P M eq : W) (h : Plane) (pad : Nat) :
    evalShiftOp .shl h.m 1 ||| (((evalShiftOp .shl h.p 1 ||| 1#64 <<< pad) ||| (eq ||| M)) ^^^
        0xffffffffffffffff#64) = (vertical ⟨P, M⟩ h eq first pad).p ∧
    (evalShiftOp .shl h.p 1 ||| 1#64 <<< pad) &&& (eq ||| M) =
        (vertical ⟨P, M⟩ h eq first pad).m := by
  simp only [vertical, shiftIn, inject, first, evalShiftOp, xor_lit]
  constructor
  · simp [BitVec.or_comm]
  · rfl

/-! ### The kept part of the state -/

private structure One (a : Call) (s : Cpu) : Prop extends Frame a s where
  one : words a = 1
  two : 2 ≤ a.m
  yb : Has s 96 a.yptr
  base : Has s 24 a.base

private theorem One.run {a : Call} {s t : Cpu} {R : List Gpr} {K : List Nat} (h : One a s)
    (ok : t.ok = true) (live : t.returned = none) (regs : ∀ r, r ∉ R → t.r r = s.r r)
    (keep : ∀ k, k % 8 = 0 → k ≤ layout.frame → k ∉ K → t.stack k = s.stack k)
    (scr : t.scratch.size = s.scratch.size)
    (hR : Gpr.rsp ∉ R ∧ Gpr.rbp ∉ R := by decide)
    (hK : ∀ k ∈ K, 48 < k ∧ k ≠ 136 ∧ k ≠ 144 ∧ k ≠ 72 := by decide) : One a t where
  toFrame := h.toFrame.run ok live regs keep scr hR (fun k hk => ⟨(hK k hk).1, (hK k hk).2.1⟩)
  one := h.one
  two := h.two
  yb := h.yb.run keep (hK := fun hm => (hK _ hm).2.2.1 rfl)
  base := h.base.run keep (hK := fun hm => (hK _ hm).2.2.2 rfl)

private theorem One.m64 {a : Call} {s : Cpu} (h : One a s) : a.m ≤ 64 := by
  have := h.one; unfold words at this; omega

/-! ### 0x1e3 with one word, and the table (0x20a) -/

/-- At 0x20a after `i` pattern bytes. -/
private structure Pop (a : Call) (i : Nat) (s : Cpu) : Prop extends One a s where
  pc : s.pc = 0x20a
  le : i ≤ a.m
  m : s.r .r11 = w a.m
  xb : s.r .rbx = a.xptr
  ctr : s.r .r8 = w i
  lead : s.r .r15 = 1#64 <<< (64 - a.m)
  score : Has s 72 (w a.m)
  tab : Tab a i s.scratch

-- The invariant places loop 4's live slots where the lowering reports them.
example {a : Call} {i : Nat} {s : Cpu} (h : Pop a i s) :
    Loop4.Head a s ⟨w a.m, w a.n, a.xptr, a.yptr, a.base, w a.m, 1#64 <<< (64 - a.m), w i⟩ :=
  { h.toSaved with
    pc := h.pc, s2 := h.m, s3 := h.n, s26 := h.xb, s27 := h.yb, s28 := h.base
    s53 := h.score, s56 := h.lead, s57 := h.ctr }

private theorem start1e3 {a : Call} {s : Cpu} (h : Cleared a s) (hw : words a = 1) :
    ∃ t, Path layout a 2 s t ∧ Pop a 0 t := by
  have h64 : a.m ≤ 64 := by unfold words at hw; omega
  have ob : evalCond .ne (flagsOfSub (s.slot 32) 0x1#64) = false := by
    rw [h.ws.val, hw]; decide
  obtain ⟨t, p, pc, ok, live, -, r8, r15, regs, s120, keep, scr⟩ :=
    run_single h.bp h.sp h.ok h.live h.pc h.ws.isSome ob
  refine ⟨t, p, ⟨⟨h.toFrame.run ok live regs keep (by rw [scr]), hw, h.two, h.yb.run keep,
    h.base.run keep⟩, pc, Nat.zero_le _, (regs .r11 (by decide)).trans h.m,
    (regs .rbx (by decide)).trans h.xb, r8, by rw [r15, h.m, lead_val h.two h64],
    by show t.stack 120 = _; rw [s120, h.m], fun b which => ?_⟩⟩
  rw [scr, show a.x.take 0 = [] from rfl, mask_nil]
  have := h.zero b 0 (by rw [hw]; decide) which
  rwa [hw, show 8 * (b.toNat * 1 + 0) = 8 * b.toNat by omega] at this

/-- One pattern byte ORs its bit into its letter's word. -/
private theorem pop_step {a : Call} {i : Nat} {s : Cpu} (hv : valid layout a = true) (h : Pop a i s)
    (lt : i < a.m) : ∃ t, Path layout a 3 s t ∧ Pop a (i+1) t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have h64 := h.m64
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have ld0 : loadHeap a s ((s.r .rbx) + (s.r .r8)) true = some (byteW c) := by
    rw [h.xb, h.ctr]; exact readX hv s hc
  have at0 : (s.slot 24) + (evalShiftOp .shl (byteW c) 3) = a.base + w (8 * c.toNat) := by
    rw [h.base.val, byte_off]
  have ld1 : loadHeap a s ((s.slot 24) + (evalShiftOp .shl (byteW c) 3)) false =
      some (mask ⟨a.x.take i, 64 - a.m, ⟨0, 0⟩⟩ c) := by
    rw [at0, readScratch hv s (by simp; have := fits_byte c a.m; omega)]
    exact h.tab c (.inr (.inl (List.mem_of_getElem? hc)))
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.r .r11)) = false := by
    rw [h.ctr, h.m, uge_w (by omega) (by omega)]; simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, r8, -, -, -, -, regs, keep, scr⟩ :=
    run_smStep hv h.size h.bp h.sp h.ok h.live h.pc h.base.isSome ld0 ld1 at0 (fits_byte c a.m) ob
  refine ⟨t, p, ⟨h.toOne.run ok live regs keep (by rw [scr, writeBytes_size]), pc, by omega,
    (regs .r11 (by decide)).trans h.m, (regs .rbx (by decide)).trans h.xb,
    by rw [r8, h.ctr, w_succ], (regs .r15 (by decide)).trans h.lead, h.score.run keep, ?_⟩⟩
  rw [scr, h.lead, h.ctr, shl_cnt _ (by omega)]
  exact tab_step1 hx lt hc h.tab (by rw [h.size]; simp)

private theorem pop_run {a : Call} (hv : valid layout a = true) :
    ∀ (r i : Nat) (s : Cpu), a.m - i = r → Pop a i s →
      ∃ t, Path layout a (3 * r) s t ∧ Pop a a.m t
  | 0, i, s, hr, h => by
    have : i = a.m := by have := h.le; omega
    subst this
    exact ⟨s, Path.nil s |>.mono (by omega), h⟩
  | r+1, i, s, hr, h => by
    obtain ⟨t, p, h'⟩ := pop_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := pop_run hv r (i+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

/-! ### Text rows (0x253) -/

/-- At 0x253 after `j` text bytes. -/
private structure Row (a : Call) (j : Nat) (s : Cpu) : Prop extends One a s where
  pc : s.pc = 0x253
  le : j ≤ a.n
  ctr : s.r .r9 = w j
  score : Has s 72 (w (D a.x (a.y.take j)))
  lead : s.r .r15 = 1#64 <<< (64 - a.m)
  rows : Rows (a.y.take j) [] [blk a (s.r .r8) (s.r .r12)] a.x
  tab : ∀ b, b ∈ a.y → loadBytes s.scratch (8 * b.toNat) 8 = some (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b)

-- Loop 5's live slots, with the two plane registers left free by `rows`.
example {a : Call} {j : Nat} {s : Cpu} (h : Row a j s) :
    Loop5.Head a s ⟨w a.n, a.yptr, a.base, w (D a.x (a.y.take j)), 1#64 <<< (64 - a.m), s.r .r8,
      s.r .r12, w j⟩ :=
  { h.toSaved with
    pc := h.pc, s3 := h.n, s27 := h.yb, s28 := h.base, s53 := h.score, s56 := h.lead
    s63 := rfl, s64 := rfl, s65 := h.ctr }

private theorem pop_end {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Pop a a.m s) :
    ∃ t, Path layout a 2 s t ∧ Row a 0 t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have h64 := h.m64
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.r .r11)) = true := by
    rw [h.ctr, h.m, uge_w (by omega) (by omega)]; simp
  obtain ⟨t, p, pc, ok, live, r8, r9, r12, regs, keep, scr⟩ :=
    run_smEnd h.bp h.sp h.ok h.live h.pc ob
  refine ⟨t, p, ⟨h.toOne.run ok live regs keep (by rw [scr]), pc, Nat.zero_le _, r9, ?_,
    (regs .r15 (by decide)).trans h.lead, ?_, fun b mem => ?_⟩⟩
  · have sc := h.score.run keep
    rwa [show a.y.take 0 = [] from rfl, D_nil, hx]
  · rw [r8, r12, show (0xffffffffffffffff#64 : W) = BitVec.allOnes 64 by decide]
    have st := rows_start a.x
    unfold start at st
    split at st
    · rw [hx] at st; exact st
    · rename_i no
      have two := h.two
      exact (no ⟨by omega, by omega⟩).elim
  · rw [scr, ← List.take_of_length_le (show a.x.length ≤ a.m by omega)]
    exact h.tab b (.inr (.inr mem))

/-- One text byte: the full single-word Myers step and the score update. -/
private theorem row_step {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Row a j s)
    (lt : j < a.n) : ∃ t, Path layout a 5 s t ∧ Row a (j+1) t := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have h64 := h.m64
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have ld0 : loadHeap a s ((s.slot 96) + (s.r .r9)) true = some (byteW b) := by
    rw [h.yb.val, h.ctr]; exact readY hv s hb
  have ld1 : loadHeap a s ((s.slot 24) + (evalShiftOp .shl (byteW b) 3)) false =
      some (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b) := by
    rw [h.base.val, byte_off, readScratch hv s (by simp; have := fits_byte b a.m; omega)]
    exact h.tab b (List.mem_of_getElem? hb)
  have ob : evalCond .uge (flagsOfSub (s.r .r9) (s.slot 88)) = false := by
    rw [h.ctr, h.n.val, uge_w (by have := n_small hv; omega) (by have := n_small hv; omega)]
    simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, -, r8, r9, -, r12, -, -, regs, -, s120, -, -, keep, scr⟩ :=
    run_sgStep h.bp h.sp h.ok h.live h.pc h.n.isSome h.yb.isSome h.base.isSome h.score.isSome
      ld0 ld1 ob
  have model := model_row (P := s.r .r8) (M := s.r .r12) h.two hx h64 h.rows hb
  have hz := horiz (s.r .r8) (s.r .r12) (mask ⟨a.x, 64 - a.m, ⟨0, 0⟩⟩ b)
  refine ⟨t, p, ⟨h.toOne.run ok live regs keep (by rw [scr]), pc, by omega,
    by rw [r9, h.ctr, w_succ], ?_, (regs .r15 (by decide)).trans h.lead, ?_, ?_⟩⟩
  · show t.stack 120 = _
    rw [s120, h.score.val, hz.1, hz.2, shr63, shr63, model.2]
  · rw [r8, r12, h.lead, hz.1, hz.2, (vert _ _ _ _ _).1, (vert _ _ _ _ _).2]
    exact model.1
  · intro c mem
    rw [scr]; exact h.tab c mem

private theorem row_end {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Row a j s)
    (done : a.n ≤ j) : ∃ t, Path layout a 2 s t ∧ Done a t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  have ob : evalCond .uge (flagsOfSub (s.r .r9) (s.slot 88)) = true := by
    rw [h.ctr, h.n.val, uge_w (by have := n_small hv; have := h.le; omega)
      (by have := n_small hv; omega)]
    simp [done]
  obtain ⟨t, p, pc, ok, live, -, regs, -, keep, scr⟩ :=
    run_sgEnd h.bp h.sp h.ok h.live h.pc h.n.isSome ob
  have sc := h.score.run keep
  rw [List.take_of_length_le (show a.y.length ≤ j by omega)] at sc
  exact ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, sc⟩

private theorem row_run {a : Call} (hv : valid layout a = true) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Row a j s →
      ∃ t, Path layout a (5 * r + 2) s t ∧ Done a t
  | 0, j, s, hr, h => by
    obtain ⟨t, p, d⟩ := row_end hv h (by omega)
    exact ⟨t, p.mono (by omega), d⟩
  | r+1, j, s, hr, h => by
    obtain ⟨t, p, h'⟩ := row_step hv h (by omega)
    obtain ⟨u, q, d⟩ := row_run hv r (j+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), d⟩

theorem single_run {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Cleared a s)
    (hw : words a = 1) : ∃ t, Path layout a (4 * a.m + 6 * a.n + 16) s t ∧ Done a t := by
  obtain ⟨s1, p1, h1⟩ := start1e3 h hw
  obtain ⟨s2, p2, h2⟩ := pop_run hv (a.m - 0) 0 s1 rfl h1
  obtain ⟨s3, p3, h3⟩ := pop_end hv h2
  obtain ⟨t, p4, d⟩ := row_run hv (a.n - 0) 0 s3 rfl h3
  exact ⟨t, (((p1.cat p2).cat p3).cat p4).mono (by omega), d⟩

end NobleByteLev.Myers.Reg
