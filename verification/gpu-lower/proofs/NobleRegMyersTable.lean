import NobleRegMyersFrame

/-!
Two or more pattern words in the regalloc build: 0x1e3 .. 0x3e6. Pattern byte
`i` sets bit `i % 64` of word `i / 64` in its letter's row of the (fully
cleared) table, then every word's planes start at P = all ones, M = 0 after
the table (`stbase`).
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

private theorem and63 {n : Nat} (hn : n < 2^64) : w n &&& 0x3f#64 = w (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, toNat_w hn]
  rw [show (0x3f#64 : W).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_w (by omega)]

private theorem one_shl {i : Nat} (hi : i < 2^64) :
    evalShiftOp .shl 0x1#64 (w i &&& 0x3f#64).toNat = 1#64 <<< (i % 64) := by
  rw [and63 hi, toNat_w (by omega)]
  simp [evalShiftOp]

/-! ### The kept part of the state -/

private structure Tb (a : Call) (s : Cpu) : Prop extends Frame a s where
  many : 2 ≤ words a
  yb : Has s 96 a.yptr
  base : Has s 24 a.base
  ws : Has s 32 (w (words a))
  top : Has s 112 (w ((a.m - 1) % 64))
  score : Has s 72 (w a.m)

private theorem Tb.run {a : Call} {s t : Cpu} {R : List Gpr} {K : List Nat} (h : Tb a s)
    (ok : t.ok = true) (live : t.returned = none) (regs : ∀ r, r ∉ R → t.r r = s.r r)
    (keep : ∀ k, k % 8 = 0 → k ≤ layout.frame → k ∉ K → t.stack k = s.stack k)
    (scr : t.scratch.size = s.scratch.size)
    (hR : Gpr.rsp ∉ R ∧ Gpr.rbp ∉ R := by decide) (hK : K = [] := by rfl) : Tb a t where
  toFrame := h.toFrame.run ok live regs keep scr hR (by subst hK; decide)
  many := h.many
  yb := h.yb.run keep (hK := by subst hK; decide)
  base := h.base.run keep (hK := by subst hK; decide)
  ws := h.ws.run keep (hK := by subst hK; decide)
  top := h.top.run keep (hK := by subst hK; decide)
  score := h.score.run keep (hK := by subst hK; decide)

/-- At 0x342 after `i` pattern bytes. -/
private structure PopM (a : Call) (i : Nat) (s : Cpu) : Prop extends Tb a s where
  pc : s.pc = 0x342
  le : i ≤ a.m
  m : s.r .r11 = w a.m
  xb : s.r .rbx = a.xptr
  ctr : s.r .r8 = w i
  tab : TabM a i s.scratch

/-! ### 0x1e3 with two or more words -/

private theorem start1e3 {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Cleared a s)
    (hw : 2 ≤ words a) : ∃ t, Path layout a 2 s t ∧ PopM a 0 t := by
  have ob : evalCond .ne (flagsOfSub (s.slot 32) 0x1#64) = true := by
    rw [h.ws.val, ne_w (by have := words_small hv; omega) (by decide)]; simp; omega
  obtain ⟨t, p, pc, ok, live, r8, regs, s120, keep, scr⟩ :=
    run_multi h.bp h.sp h.ok h.live h.pc h.ws.isSome ob
  have big : 48 ≤ a.n := by
    obtain ⟨-, -, hmn, -⟩ := valid_extent hv
    have := h.two
    unfold words at hw; omega
  refine ⟨t, p, ⟨⟨h.toFrame.run ok live regs keep (by rw [scr]), hw, h.yb.run keep,
    h.base.run keep, h.ws.run keep, h.top.run keep, by show t.stack 120 = _; rw [s120, h.m]⟩,
    pc, Nat.zero_le _, (regs .r11 (by decide)).trans h.m, (regs .rbx (by decide)).trans h.xb, r8,
    fun b k hk => ?_⟩⟩
  rw [scr, show part a 0 k = [] by simp [part], mask_nil]
  exact h.zero b k hk (.inl big)

/-! ### Populate (0x342) -/

/-- One pattern byte. -/
private theorem pop_step {a : Call} {i : Nat} {s : Cpu} (hv : valid layout a = true) (h : PopM a i s)
    (lt : i < a.m) : ∃ t, Path layout a 4 s t ∧ PopM a (i+1) t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  have hW := words_small hv
  have hm := m_small hv
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hk0 : i / 64 < words a := by unfold words; omega
  have off : 8 * (c.toNat * words a + i / 64) + 8 ≤ 2048 + 40 * a.m := by
    have := row_lt c.toNat_lt hk0
    have := h.many
    have hw : words a = (a.m + 63) / 64 := rfl
    omega
  have ld0 : loadHeap a s ((s.r .rbx) + (s.r .r8)) true = some (byteW c) := by
    rw [h.xb, h.ctr]; exact readX hv s hc
  have idx : evalShiftOp .shl ((byteW c * (s.slot 32)) + (evalShiftOp .shr (s.r .r8) 6)) 3 =
      w (8 * (c.toNat * words a + i / 64)) := by
    rw [h.ws.val, h.ctr, byteW_w, mul_w c.toNat_lt hW, shr_w 6 (by decide) (by omega), w_add,
      shl_w (by decide) (by have := row_lt c.toNat_lt hk0; omega)]
    congr 1; omega
  have at0 : (s.slot 24) + (evalShiftOp .shl ((byteW c * (s.slot 32)) +
      (evalShiftOp .shr (s.r .r8) 6)) 3) = a.base + w (8 * (c.toNat * words a + i / 64)) := by
    rw [idx, h.base.val]
  have ld1 : loadHeap a s ((s.slot 24) + (evalShiftOp .shl ((byteW c * (s.slot 32)) +
      (evalShiftOp .shr (s.r .r8) 6)) 3)) false =
      some (mask ⟨part a i (i / 64), 0, ⟨0, 0⟩⟩ c) := by
    rw [at0, readScratch hv s (by simp; omega)]
    exact h.tab c _ hk0
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.r .r11)) = false := by
    rw [h.ctr, h.m, uge_w (by omega) (by omega)]; simp; omega
  obtain ⟨t, p, pc, ok, live, -, -, r8, -, -, -, -, -, regs, keep, scr⟩ :=
    run_popStep hv h.size h.bp h.sp h.ok h.live h.pc h.ws.isSome h.base.isSome ld0 ld1 at0 off ob
  refine ⟨t, p, ⟨h.toTb.run ok live regs keep (by rw [scr, writeBytes_size]), pc, by omega,
    (regs .r11 (by decide)).trans h.m, (regs .rbx (by decide)).trans h.xb,
    by rw [r8, h.ctr, w_succ], ?_⟩⟩
  have room : 2048 * words a ≤ s.scratch.size := by
    rw [h.size, layout_space]
    have hw : words a = (a.m + 63) / 64 := rfl
    omega
  rw [scr, h.ctr, one_shl (by omega)]
  exact tab_step hx lt hc h.tab room

private theorem pop_run {a : Call} (hv : valid layout a = true) :
    ∀ (r i : Nat) (s : Cpu), a.m - i = r → PopM a i s →
      ∃ t, Path layout a (4 * r) s t ∧ PopM a a.m t
  | 0, i, s, hr, h => by
    have : i = a.m := by have := h.le; omega
    subst this
    exact ⟨s, (Path.nil s).mono (by omega), h⟩
  | r+1, i, s, hr, h => by
    obtain ⟨t, p, h'⟩ := pop_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := pop_run hv r (i+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

/-! ### Initial planes (0x3b5) -/

/-- At 0x3b5 after `k` initialised words. -/
private structure Pl (a : Call) (k : Nat) (s : Cpu) : Prop extends Tb a s where
  pc : s.pc = 0x3b5
  le : k ≤ words a
  st : s.r .r9 = a.base + w (stbase a)
  off : s.r .r8 = w (16 * k)
  idx : s.r .r10 = w k
  tab : TabM a a.m s.scratch
  init : ∀ q, q < k → loadBytes s.scratch (stbase a + 16 * q) 8 = some (BitVec.allOnes 64) ∧
    loadBytes s.scratch (stbase a + 16 * q + 8) 8 = some 0

private theorem pop_end {a : Call} {s : Cpu} (hv : valid layout a = true) (h : PopM a a.m s) :
    ∃ t, Path layout a 2 s t ∧ Pl a 0 t := by
  have hW := words_small hv
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.r .r11)) = true := by
    have := m_small hv
    rw [h.ctr, h.m, uge_w (by omega) (by omega)]; simp
  obtain ⟨t, p, pc, ok, live, r8, r9, r10, regs, keep, scr⟩ :=
    run_popEnd h.bp h.sp h.ok h.live h.pc h.ws.isSome h.base.isSome ob
  refine ⟨t, p, ⟨h.toTb.run ok live regs keep (by rw [scr]), pc, Nat.zero_le _, ?_, r8, r10,
    by rw [scr]; exact h.tab, by simp⟩⟩
  rw [r9, h.base.val, h.ws.val, shl_w (by decide) (by omega)]
  unfold stbase
  congr 2
  omega

/-- One word's initial planes. -/
private theorem pl_step {a : Call} {k : Nat} {s : Cpu} (hv : valid layout a = true) (h : Pl a k s)
    (lt : k < words a) : ∃ t, Path layout a 4 s t ∧ Pl a (k+1) t := by
  have hW := words_small hv
  have room := budget a
  have ob : evalCond .uge (flagsOfSub (s.r .r10) (s.slot 32)) = false := by
    rw [h.idx, h.ws.val, uge_w (by omega) (by omega)]; simp; omega
  have at0 : (s.r .r9) + (s.r .r8) = a.base + w (stbase a + 16 * k) := by
    rw [h.st, h.off, addr_cat]
  have at1 : (s.r .r9) + ((s.r .r8) + 0x8#64) = a.base + w (stbase a + 16 * k + 8) := by
    rw [h.st, h.off, show (0x8#64 : W) = w 8 from rfl, w_add, addr_cat, Nat.add_assoc]
  obtain ⟨t, p, pc, ok, live, -, -, r8, r10, -, regs, keep, scr⟩ :=
    run_plStep hv h.size h.bp h.sp h.ok h.live h.pc h.ws.isSome at0 (by simp; omega) at1
      (by simp; omega) ob
  refine ⟨t, p, ⟨h.toTb.run ok live regs keep (by rw [scr]; simp only [writeBytes_size]), pc,
    by omega, (regs .r9 (by decide)).trans h.st, ?_, by rw [r10, h.idx, w_succ], ?_, ?_⟩⟩
  · rw [r8, h.off, show (0x10#64 : W) = w 16 from rfl, w_add,
      show 16 * k + 16 = 16 * (k + 1) by omega]
  · intro b q hq
    rw [scr, preserve _ _ _ _ _ _ (.inr (by have := table_below (b := b) hq; omega)),
      preserve _ _ _ _ _ _ (.inr (by have := table_below (b := b) hq; omega))]
    exact h.tab b q hq
  · intro q hq
    rw [scr]
    have sz : stbase a + 16 * k + 16 ≤ s.scratch.size := by rw [h.size]; simp; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with old | rfl
    · rw [preserve _ _ _ _ _ _ (.inr (by omega)), preserve _ _ _ _ _ _ (.inr (by omega)),
        preserve _ _ _ _ _ _ (.inr (by omega)), preserve _ _ _ _ _ _ (.inr (by omega))]
      exact h.init q old
    · constructor
      · rw [preserve _ _ _ _ _ _ (.inr (by omega)), roundtrip8 _ _ _ (by omega)]
        rfl
      · rw [roundtrip8 _ _ _ (by simp only [writeBytes_size]; omega)]
        rfl

private theorem pl_run {a : Call} (hv : valid layout a = true) :
    ∀ (r k : Nat) (s : Cpu), words a - k = r → Pl a k s →
      ∃ t, Path layout a (4 * r) s t ∧ Pl a (words a) t
  | 0, k, s, hr, h => by
    have : k = words a := by have := h.le; omega
    subst this
    exact ⟨s, (Path.nil s).mono (by omega), h⟩
  | r+1, k, s, hr, h => by
    obtain ⟨t, p, h'⟩ := pl_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := pl_run hv r (k+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

theorem multi_setup {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Cleared a s)
    (hw : 2 ≤ words a) : ∃ t, Path layout a (4 * a.m + 5 * words a + 16) s t ∧ Multi a t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  obtain ⟨s1, p1, h1⟩ := start1e3 hv h hw
  obtain ⟨s2, p2, h2⟩ := pop_run hv (a.m - 0) 0 s1 rfl h1
  obtain ⟨s3, p3, h3⟩ := pop_end hv h2
  obtain ⟨s4, p4, h4⟩ := pl_run hv (words a - 0) 0 s3 rfl h3
  have ob : evalCond .uge (flagsOfSub (s4.r .r10) (s4.slot 32)) = true := by
    have := words_small hv
    rw [h4.idx, h4.ws.val, uge_w (by omega) (by omega)]; simp
  obtain ⟨t, p5, pc, ok, live, -, regs, -, keep, scr⟩ :=
    run_plEnd h4.bp h4.sp h4.ok h4.live h4.pc h4.ws.isSome ob
  have b5 := h4.toTb.run ok live regs keep (by rw [scr])
  have big : 64 < a.m := by have := h.two; unfold words at hw; omega
  refine ⟨t, ((((p1.cat p2).cat p3).cat p4).cat p5).mono (by omega),
    ⟨b5.toFrame, pc, b5.ws, b5.top, b5.yb, b5.base, b5.score, (regs .r9 (by decide)).trans h4.st,
      ?_, ?_⟩⟩
  · intro b _ k hk
    rw [scr, h4.tab b k hk, part_full hx]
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
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [scr]; exact (h4.init k hk).1
    · rw [scr]; exact (h4.init k hk).2

end NobleByteLev.Myers.Reg
