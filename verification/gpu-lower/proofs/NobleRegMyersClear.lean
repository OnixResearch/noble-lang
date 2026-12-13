import NobleRegMyersFrame

/-!
0x0e8 .. 0x1e3 of the regalloc build: word count and top bit, then either the
sparse clear (the table words of every pattern and text byte, for texts
shorter than 48 bytes) or the full clear of all 32·W lines of 64 bytes.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Arithmetic in the operand order of the runs -/

private theorem words_val {m : Nat} (hm : m < 2^30) :
    evalShiftOp .shr (w m + 0x3f#64) 6 = w ((m + 63) / 64) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : m < 2^64 := by omega
  have h2 : m + 63 < 2^64 := by omega
  simp only [evalShiftOp, w, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rw [Nat.mod_eq_of_lt (show (m + 63) / 64 < 2^64 by omega)]

private theorem top_val {m : Nat} (hm : m < 2^30) (h1 : 1 ≤ m) :
    (w m - 0x1#64) &&& 0x3f#64 = w ((m - 1) % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2^64 = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show m < 2^64 by omega), show (2^64 - 1 % 2^64 + m) % 2^64 = m - 1 by omega,
    Nat.mod_eq_of_lt (show (m - 1) % 64 < 2^64 by omega)]

private theorem mul32 {W : Nat} (hW : W < 2^30) : w W * 0x20#64 = w (32 * W) := by
  apply BitVec.eq_of_toNat_eq
  simp [w, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

/-! ### The kept part of the state -/

/-- Everything `Cleared` needs except the PC and the zero table words. -/
private structure Base (a : Call) (s : Cpu) : Prop extends Frame a s where
  two : 2 ≤ a.m
  m : s.r .r11 = w a.m
  xb : s.r .rbx = a.xptr
  yb : Has s 96 a.yptr
  base : Has s 24 a.base
  ws : Has s 32 (w (words a))
  top : Has s 112 (w ((a.m - 1) % 64))

/-- The end of a run that writes none of `Base`'s registers or slots. -/
private theorem Base.run {a : Call} {s t : Cpu} {R : List Gpr} {K : List Nat} (h : Base a s)
    (ok : t.ok = true) (live : t.returned = none) (regs : ∀ r, r ∉ R → t.r r = s.r r)
    (keep : ∀ k, k % 8 = 0 → k ≤ layout.frame → k ∉ K → t.stack k = s.stack k)
    (scr : t.scratch.size = s.scratch.size)
    (hR : Gpr.rsp ∉ R ∧ Gpr.rbp ∉ R ∧ Gpr.r11 ∉ R ∧ Gpr.rbx ∉ R := by decide)
    (hK : ∀ k ∈ K, 48 < k ∧ k ≠ 136 ∧ k ≠ 144 ∧ k ≠ 72 ∧ k ≠ 80 ∧ k ≠ 160 := by decide) :
    Base a t where
  toFrame := h.toFrame.run ok live regs keep scr ⟨hR.1, hR.2.1⟩
    (fun k hk => ⟨(hK k hk).1, (hK k hk).2.1⟩)
  two := h.two
  m := (regs .r11 hR.2.2.1).trans h.m
  xb := (regs .rbx hR.2.2.2).trans h.xb
  yb := h.yb.run keep (hK := fun hm => (hK _ hm).2.2.1 rfl)
  base := h.base.run keep (hK := fun hm => (hK _ hm).2.2.2.1 rfl)
  ws := h.ws.run keep (hK := fun hm => (hK _ hm).2.2.2.2.1 rfl)
  top := h.top.run keep (hK := fun hm => (hK _ hm).2.2.2.2.2 rfl)

/-- 0x0e8: word count and top bit, then the text length decides the clear. -/
private theorem base0e8 {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Setup a s) :
    ∃ t, Path layout a 1 s t ∧ Base a t ∧ t.pc = if 48 ≤ a.n then 0x178 else 0x117 := by
  have hm := m_small hv
  have cond : evalCond .uge (flagsOfSub (s.slot 88) 0x30#64) = decide (48 ≤ a.n) := by
    rw [h.n.val]; exact uge_w (by have := n_small hv; omega) (by decide)
  have finish : ∀ t : Cpu, t.ok = true → t.returned = none → (∀ r, r ∉ [Gpr.rax, Gpr.r8] →
      t.r r = s.r r) → t.stack 160 = some ((s.r .r11 - 0x1#64) &&& 0x3f#64) →
      t.stack 80 = some (evalShiftOp .shr (s.r .r11 + 0x3f#64) 6) →
      (∀ k, k % 8 = 0 → k ≤ layout.frame → k ∉ [160, 80] → t.stack k = s.stack k) →
      t.scratch = s.scratch → Base a t := fun t ok live regs s160 s80 keep scr =>
    { toFrame := h.toFrame.run ok live regs keep (by rw [scr])
      two := h.two
      m := (regs .r11 (by decide)).trans h.m
      xb := (regs .rbx (by decide)).trans h.xb
      yb := h.yb.run keep
      base := h.base.run keep
      ws := by show t.stack 80 = _; rw [s80, h.m, words_val hm]; rfl
      top := by show t.stack 160 = _; rw [s160, h.m, top_val hm (by have := h.two; omega)] }
  by_cases big : 48 ≤ a.n
  · obtain ⟨t, p, pc, ok, live, -, -, regs, -, s160, s80, keep, scr⟩ :=
      run_large h.bp h.sp h.ok h.live h.pc h.n.isSome (by rw [cond]; simp [big])
    exact ⟨t, p, finish t ok live regs s160 s80 keep scr, by rw [pc]; simp [big]⟩
  · obtain ⟨t, p, pc, ok, live, -, -, regs, -, s160, s80, keep, scr⟩ :=
      run_small h.bp h.sp h.ok h.live h.pc h.n.isSome (by rw [cond]; simp [big])
    exact ⟨t, p, finish t ok live regs s160 s80 keep scr, by rw [pc]; simp [big]⟩

private theorem cleared_of {a : Call} {s : Cpu} (h : Base a s) (pc : s.pc = 0x1e3)
    (zero : ∀ (b : UInt8) (k : Nat), k < words a → (48 ≤ a.n ∨ b ∈ a.x ∨ b ∈ a.y) →
      loadBytes s.scratch (8 * (b.toNat * words a + k)) 8 = some 0) : Cleared a s :=
  ⟨h.toFrame, pc, h.two, h.m, h.xb, h.yb, h.base, h.ws, h.top, zero⟩

/-! ### Sparse clear: pattern bytes (0x11a) -/

/-- At 0x11a after `i` pattern bytes. -/
private structure Px (a : Call) (i : Nat) (s : Cpu) : Prop extends Base a s where
  pc : s.pc = 0x11a
  le : i ≤ a.m
  ctr : s.r .r8 = w i
  zero : ∀ b, b ∈ a.x.take i → loadBytes s.scratch (8 * b.toNat) 8 = some 0

private theorem px_start {a : Call} {s : Cpu} (h : Base a s) (pc : s.pc = 0x117) :
    ∃ t, Path layout a 1 s t ∧ Px a 0 t := by
  obtain ⟨t, p, pc', ok, live, r8, regs, keep, scr⟩ := run_pxStart h.bp h.sp h.ok h.live pc
  exact ⟨t, p, h.run ok live regs keep (by rw [scr]), pc', Nat.zero_le _, r8, by simp⟩

private theorem px_step {a : Call} {i : Nat} {s : Cpu} (hv : valid layout a = true) (h : Px a i s)
    (lt : i < a.m) : ∃ t, Path layout a 3 s t ∧ Px a (i+1) t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have ld : loadHeap a s ((s.r .rbx) + (s.r .r8)) true = some (byteW c) := by
    rw [h.xb, h.ctr]; exact readX hv s hc
  have at0 : (s.slot 24) + (evalShiftOp .shl (byteW c) 3) = a.base + w (8 * c.toNat) := by
    rw [h.base.val, byte_off]
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.r .r11)) = false := by
    rw [h.ctr, h.m, uge_w (by have := m_small hv; omega) (by have := m_small hv; omega)]
    simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, r8, -, -, regs, keep, scr⟩ :=
    run_pxStep hv h.size h.bp h.sp h.ok h.live h.pc h.base.isSome ld at0 (fits_byte c a.m) ob
  refine ⟨t, p, h.run ok live regs keep (by rw [scr, writeBytes_size]), pc, by omega,
    by rw [r8, h.ctr, w_succ], fun b mem => ?_⟩
  rw [scr]
  apply zero_word _ _ (by rw [h.size]; exact fits_byte c a.m)
  intro ne
  rw [List.take_add_one, List.mem_append] at mem
  rcases mem with old | last
  · exact h.zero b old
  · rw [hc] at last; simp at last; exact absurd last ne

/-! ### Sparse clear: text bytes (0x144) -/

/-- At 0x144 after all pattern bytes and `j` text bytes. -/
private structure Py (a : Call) (j : Nat) (s : Cpu) : Prop extends Base a s where
  pc : s.pc = 0x144
  le : j ≤ a.n
  ctr : s.r .r8 = w j
  zero : ∀ b, (b ∈ a.x ∨ b ∈ a.y.take j) → loadBytes s.scratch (8 * b.toNat) 8 = some 0

private theorem px_end {a : Call} {i : Nat} {s : Cpu} (hv : valid layout a = true) (h : Px a i s)
    (done : a.m ≤ i) : ∃ t, Path layout a 2 s t ∧ Py a 0 t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.r .r11)) = true := by
    rw [h.ctr, h.m, uge_w (by have := m_small hv; have := h.le; omega)
      (by have := m_small hv; omega)]
    simp [done]
  obtain ⟨t, p, pc, ok, live, r8, regs, keep, scr⟩ := run_pxEnd h.bp h.sp h.ok h.live h.pc ob
  refine ⟨t, p, h.run ok live regs keep (by rw [scr]), pc, Nat.zero_le _, r8, fun b mem => ?_⟩
  rw [scr]
  rcases mem with inx | iny
  · exact h.zero b (by rw [List.take_of_length_le (by omega)]; exact inx)
  · simp at iny

private theorem px_run {a : Call} (hv : valid layout a = true) :
    ∀ (r i : Nat) (s : Cpu), a.m - i = r → Px a i s → ∃ t, Path layout a (3 * r + 2) s t ∧ Py a 0 t
  | 0, i, s, hr, h => by
    obtain ⟨t, p, rest⟩ := px_end hv h (by omega)
    exact ⟨t, p.mono (by omega), rest⟩
  | r+1, i, s, hr, h => by
    obtain ⟨t, p, h'⟩ := px_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := px_run hv r (i+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

private theorem py_step {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Py a j s)
    (lt : j < a.n) : ∃ t, Path layout a 3 s t ∧ Py a (j+1) t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  obtain ⟨c, hc⟩ : ∃ c, a.y[j]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have ld : loadHeap a s ((s.slot 96) + (s.r .r8)) true = some (byteW c) := by
    rw [h.yb.val, h.ctr]; exact readY hv s hc
  have at0 : (s.slot 24) + (evalShiftOp .shl (byteW c) 3) = a.base + w (8 * c.toNat) := by
    rw [h.base.val, byte_off]
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.slot 88)) = false := by
    rw [h.ctr, h.n.val, uge_w (by have := n_small hv; omega) (by have := n_small hv; omega)]
    simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, -, r8, -, -, regs, keep, scr⟩ :=
    run_pyStep hv h.size h.bp h.sp h.ok h.live h.pc h.n.isSome h.yb.isSome h.base.isSome ld at0
      (fits_byte c a.m) ob
  refine ⟨t, p, h.run ok live regs keep (by rw [scr, writeBytes_size]), pc, by omega,
    by rw [r8, h.ctr, w_succ], fun b mem => ?_⟩
  rw [scr]
  apply zero_word _ _ (by rw [h.size]; exact fits_byte c a.m)
  intro ne
  rcases mem with inx | iny
  · exact h.zero b (.inl inx)
  · rw [List.take_add_one, List.mem_append] at iny
    rcases iny with old | last
    · exact h.zero b (.inr old)
    · rw [hc] at last; simp at last; exact absurd last ne

private theorem py_end {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Py a j s)
    (done : a.n ≤ j) (small : a.n < 48) : ∃ t, Path layout a 2 s t ∧ Cleared a t := by
  obtain ⟨-, hy, hmn, -⟩ := valid_extent hv
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.slot 88)) = true := by
    rw [h.ctr, h.n.val, uge_w (by have := n_small hv; have := h.le; omega)
      (by have := n_small hv; omega)]
    simp [done]
  obtain ⟨t, p, pc, ok, live, -, regs, -, keep, scr⟩ :=
    run_pyEnd h.bp h.sp h.ok h.live h.pc h.n.isSome ob
  refine ⟨t, p, cleared_of (h.run ok live regs keep (by rw [scr])) pc ?_⟩
  have w1 : words a = 1 := by have := h.two; unfold words; omega
  intro b k hk which
  rw [w1] at hk ⊢
  have k0 : k = 0 := by omega
  subst k0
  rw [scr, show 8 * (b.toNat * 1 + 0) = 8 * b.toNat by omega]
  apply h.zero b
  rcases which with big | inx | iny
  · omega
  · exact .inl inx
  · exact .inr (by rw [List.take_of_length_le (by omega)]; exact iny)

private theorem py_run {a : Call} (hv : valid layout a = true) (small : a.n < 48) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Py a j s →
      ∃ t, Path layout a (3 * r + 2) s t ∧ Cleared a t
  | 0, j, s, hr, h => by
    obtain ⟨t, p, rest⟩ := py_end hv h (by omega) small
    exact ⟨t, p.mono (by omega), rest⟩
  | r+1, j, s, hr, h => by
    obtain ⟨t, p, h'⟩ := py_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := py_run hv small r (j+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

/-! ### Full clear: 32·W lines of 64 bytes (0x195) -/

/-- At 0x195 after `l` cleared lines. -/
private structure Ln (a : Call) (l : Nat) (s : Cpu) : Prop extends Base a s where
  pc : s.pc = 0x195
  le : l ≤ 32 * words a
  ctr : s.r .r9 = w l
  lim : s.r .r15 = w (32 * words a)
  k32 : s.r .r12 = 0x20#64
  k40 : s.r .r13 = 0x28#64
  k56 : s.r .r14 = 0x38#64
  zero : ∀ q, q < 8 * l → loadBytes s.scratch (8 * q) 8 = some 0

private theorem ln_start {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Base a s)
    (pc : s.pc = 0x178) : ∃ t, Path layout a 1 s t ∧ Ln a 0 t := by
  obtain ⟨t, p, pc', ok, live, r9, r12, r13, r14, r15, regs, keep, scr⟩ :=
    run_lnStart h.bp h.sp h.ok h.live pc h.ws.isSome
  refine ⟨t, p, h.run ok live regs keep (by rw [scr]), pc', Nat.zero_le _, r9, ?_, r12, r13, r14,
    by simp⟩
  rw [r15, h.ws.val, mul32 (by have := words_small hv; omega)]

private theorem ln_end {a : Call} {l : Nat} {s : Cpu} (hv : valid layout a = true) (h : Ln a l s)
    (done : 32 * words a ≤ l) : ∃ t, Path layout a 1 s t ∧ Cleared a t := by
  have ob : evalCond .uge (flagsOfSub (s.r .r9) (s.r .r15)) = true := by
    have := words_small hv
    rw [h.ctr, h.lim, uge_w (by have := h.le; omega) (by omega)]; simp [done]
  obtain ⟨t, p, pc, ok, live, regs, -, keep, scr⟩ := run_lnEnd h.bp h.sp h.ok h.live h.pc ob
  refine ⟨t, p, cleared_of (h.run ok live regs keep (by rw [scr])) pc ?_⟩
  intro b k hk _
  rw [scr]
  apply h.zero
  have := b.toNat_lt
  have : b.toNat * words a + k < 256 * words a := by
    have := Nat.mul_le_mul_right (words a) (show b.toNat + 1 ≤ 256 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  omega

private theorem ln_step {a : Call} {l : Nat} {s : Cpu} (hv : valid layout a = true) (h : Ln a l s)
    (lt : l < 32 * words a) : ∃ t, Path layout a 10 s t ∧ Ln a (l+1) t := by
  have hW := words_small hv
  have room : 64 * l + 64 ≤ 2048 + 40 * a.m := by
    have := h.two
    have hw : words a = (a.m + 63) / 64 := rfl
    omega
  have ob : evalCond .uge (flagsOfSub (s.r .r9) (s.r .r15)) = false := by
    rw [h.ctr, h.lim, uge_w (by omega) (by omega)]; simp; omega
  have line : (s.slot 24) + (evalShiftOp .shl (s.r .r9) 6) = a.base + w (64 * l) := by
    rw [h.base.val, h.ctr, line_off (by omega)]
  have off : ∀ k : Nat, (s.slot 24) + (evalShiftOp .shl (s.r .r9) 6) + BitVec.ofNat 64 k =
      a.base + w (64 * l + k) := fun k => by rw [line, addr_native]
  obtain ⟨t, p, pc, ok, live, -, -, r9, -, regs, keep, scr⟩ :=
    run_lnStep hv h.size h.bp h.sp h.ok h.live h.pc h.base.isSome line (by simp; omega)
      (off 8) (by simp; omega) (off 16) (by simp; omega) (off 24) (by simp; omega)
      (by rw [h.k32]; exact off 32) (by simp; omega) (by rw [h.k40]; exact off 40) (by simp; omega)
      (off 48) (by simp; omega) (by rw [h.k56]; exact off 56) (by simp; omega) ob
  refine ⟨t, p, h.run ok live regs keep (by rw [scr]; simp only [writeBytes_size]), pc, by omega,
    by rw [r9, h.ctr, w_succ], (regs .r15 (by decide)).trans h.lim,
    (regs .r12 (by decide)).trans h.k32, (regs .r13 (by decide)).trans h.k40,
    (regs .r14 (by decide)).trans h.k56, fun q hq => ?_⟩
  rw [scr]
  exact line_zero _ l (by rw [h.size]; exact room) h.zero q hq

private theorem ln_run {a : Call} (hv : valid layout a = true) :
    ∀ (r l : Nat) (s : Cpu), 32 * words a - l = r → Ln a l s →
      ∃ t, Path layout a (10 * r + 1) s t ∧ Cleared a t
  | 0, l, s, hr, h => by
    obtain ⟨t, p, c⟩ := ln_end hv h (by omega)
    exact ⟨t, p.mono (by omega), c⟩
  | r+1, l, s, hr, h => by
    obtain ⟨t, p, h'⟩ := ln_step hv h (by omega)
    obtain ⟨u, q, c⟩ := ln_run hv r (l+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), c⟩

/-! ### The region -/

theorem clear_run {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Setup a s) :
    ∃ t, Path layout a (4 * (a.m + a.n) + 320 * words a + 16) s t ∧ Cleared a t := by
  obtain ⟨s0, p0, b0, pc0⟩ := base0e8 hv h
  by_cases small : a.n < 48
  · simp only [show ¬(48 ≤ a.n) by omega, ↓reduceIte] at pc0
    obtain ⟨s1, p1, h1⟩ := px_start b0 pc0
    obtain ⟨s2, p2, h2⟩ := px_run hv (a.m - 0) 0 s1 rfl h1
    obtain ⟨t, p3, c3⟩ := py_run hv small (a.n - 0) 0 s2 rfl h2
    exact ⟨t, (((p0.cat p1).cat p2).cat p3).mono (by omega), c3⟩
  · simp only [show 48 ≤ a.n by omega, ↓reduceIte] at pc0
    obtain ⟨s1, p1, h1⟩ := ln_start hv b0 pc0
    obtain ⟨t, p2, c2⟩ := ln_run hv (32 * words a - 0) 0 s1 rfl h1
    exact ⟨t, ((p0.cat p1).cat p2).mono (by omega), c2⟩

end NobleByteLev.Myers.Reg
