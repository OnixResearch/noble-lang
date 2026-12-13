import NobleRegMyersFrame

/-!
Prologue, the two early exits (no pattern byte, one pattern byte), the handoff
to `Setup` for two or more pattern bytes, and the epilogue of the regalloc
build. Everything after the prologue's first fragment comes from the run
summaries in `NobleRegMyersRuns`.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Facts about the call -/

private theorem sp_bounds {a : Call} (hv : valid layout a = true) :
    176 ≤ a.sp.toNat ∧ a.sp.toNat + 8 < 2^64 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  simp only [Layout.frame, layout_locals] at hv
  omega

private theorem m_lt {a : Call} (hv : valid layout a = true) : a.m < 2^30 := by
  obtain ⟨-, -, hmn, hb⟩ := valid_extent hv
  omega

private theorem n_lt {a : Call} (hv : valid layout a = true) : a.n < 2^30 := by
  obtain ⟨-, -, -, hb⟩ := valid_extent hv
  omega

private theorem regs_mn {a : Call} (hv : valid layout a = true) :
    a.regs .rdx = w a.m ∧ a.regs .rcx = w a.n := by
  obtain ⟨hm, hn⟩ := valid_regs hv
  have := m_lt hv
  have := n_lt hv
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [toNat_w (by omega)] <;> assumption

private theorem byteW_inj {x y : UInt8} (h : byteW x = byteW y) : x = y := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  rw [byteW_w, byteW_w] at h
  have := congrArg BitVec.toNat h
  rw [toNat_w (by omega), toNat_w (by omega)] at this
  exact UInt8.toNat_inj.mp this

private theorem eqbit_byte (x y : UInt8) :
    evalCond .eq (flagsOfSub (byteW x) (byteW y)) = (x == y) := by
  simp only [evalCond, flagsOfSub]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨byteW_inj, fun h => h ▸ rfl⟩

private theorem test_bit (c : Bool) : evalCond .ne (flagsOfTest (w c.toNat)) = c := by
  cases c <;> decide

private theorem ule_w {i n : Nat} (hi : i < 2^64) (hn : n < 2^64) :
    evalCond .ule (flagsOfSub (w i) (w n)) = decide (i ≤ n) := by
  rw [Bool.eq_iff_iff]
  simp only [evalCond, flagsOfSub, toNat_w hi, toNat_w hn, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro (h | h)
    · omega
    · have := congrArg BitVec.toNat h
      rw [toNat_w hi, toNat_w hn] at this
      omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact .inl h
    · exact .inr (by rw [h])

/-! ### Prologue (0x000) -/

private def pro (a : Call) : Cpu := s000 a (entry layout a)

private theorem pro_rsp {a : Call} (hv : valid layout a = true) :
    (pro a).r .rsp = a.sp - w layout.frame := by
  obtain ⟨h176, -⟩ := sp_bounds hv
  show evalAluOp .sub (a.regs .rsp - 8 - 8 - 8 - 8 - 8 - 8) ((0x80#32).signExtend 64) =
    a.sp - w layout.frame
  apply BitVec.eq_of_toNat_eq
  unfold Call.sp at h176
  simp [evalAluOp, w, BitVec.toNat_sub, Call.sp]
  omega

private theorem pro_rbp {a : Call} (hv : valid layout a = true) : (pro a).r .rbp = a.sp - 48 := by
  obtain ⟨h176, -⟩ := sp_bounds hv
  show a.regs .rsp - 8 - 8 - 8 - 8 - 8 - 8 = a.sp - 48
  apply BitVec.eq_of_toNat_eq
  unfold Call.sp at h176
  simp [BitVec.toNat_sub, Call.sp]
  omega

private theorem pro_ok {a : Call} (hv : valid layout a = true) : (pro a).ok = true := by
  obtain ⟨h176, h8⟩ := sp_bounds hv
  unfold Call.sp at h176 h8
  simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, inFrame, arith, Layout.frame,
    Call.sp, Cpu.slot, updateReg, BitVec.toNat_sub]
  refine ⟨by omega, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_sub, evalAluOp, w] <;> omega

private theorem pro_stack {a : Call} (hv : valid layout a = true) (k : Nat) :
    (pro a).stack k =
      if k = 136 then some (a.regs .rcx)
      else if k = 48 then some (a.regs .rbp) else if k = 40 then some (a.regs .r15)
      else if k = 32 then some (a.regs .r14) else if k = 24 then some (a.regs .r13)
      else if k = 16 then some (a.regs .r12) else if k = 8 then some (a.regs .rbx) else none := by
  obtain ⟨h176, h8⟩ := sp_bounds hv
  unfold Call.sp at h176 h8
  have k1 : (a.regs .rsp).toNat - (18446744073709551608 + (a.regs .rsp).toNat) % 18446744073709551616
    = 8 := by omega
  have k2 : (a.regs .rsp).toNat - (18446744073709551608 + (18446744073709551608 +
    (a.regs .rsp).toNat)) % 18446744073709551616 = 16 := by omega
  have k3 : (a.regs .rsp).toNat - (18446744073709551608 + (18446744073709551608 +
    (18446744073709551608 + (a.regs .rsp).toNat))) % 18446744073709551616 = 24 := by omega
  have k4 : (a.regs .rsp).toNat - (18446744073709551608 + (18446744073709551608 +
    (18446744073709551608 + (18446744073709551608 + (a.regs .rsp).toNat)))) %
    18446744073709551616 = 32 := by omega
  have k5 : (a.regs .rsp).toNat - (18446744073709551608 + (18446744073709551608 +
    (18446744073709551608 + (18446744073709551608 + (18446744073709551608 +
    (a.regs .rsp).toNat))))) % 18446744073709551616 = 40 := by omega
  have k6 : (a.regs .rsp).toNat - (18446744073709551608 + (18446744073709551608 +
    (18446744073709551608 + (18446744073709551608 + (18446744073709551608 +
    (18446744073709551608 + (a.regs .rsp).toNat)))))) % 18446744073709551616 = 48 := by omega
  simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, inFrame, arith, Layout.frame,
    Call.sp, Cpu.slot, updateReg, BitVec.toNat_sub, k1, k2, k3, k4, k5, k6]

private theorem pro_frame {a : Call} (hv : valid layout a = true) : Frame a (pro a) where
  ok := pro_ok hv
  live := rfl
  sp := pro_rsp hv
  bp := pro_rbp hv
  bx := by rw [pro_stack hv]; rfl
  r12 := by rw [pro_stack hv]; rfl
  r13 := by rw [pro_stack hv]; rfl
  r14 := by rw [pro_stack hv]; rfl
  r15 := by rw [pro_stack hv]; rfl
  rbp := by rw [pro_stack hv]; rfl
  size := by simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith]
  n := by
    show (pro a).stack 136 = some (w a.n)
    rw [pro_stack hv, (regs_mn hv).2]
    rfl

private theorem pro_regs {a : Call} (hv : valid layout a = true) :
    (pro a).r .r8 = a.ctx ∧ (pro a).r .r9 = a.io ∧ (pro a).r .r11 = w a.m ∧
      (pro a).r .rcx = w a.n ∧ (pro a).r .r10 = w 1 := by
  have hn := n_lt hv
  have nb : a.n ≤ 1073741823 := (valid_extent hv).2.2.2
  have bit : evalCond .ule (flagsOfSub (w a.n) 1073741823#64) = true := by
    rw [show (1073741823#64 : W) = w 1073741823 from rfl, ule_w (by omega) (by decide)]
    simpa using nb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith, updateReg, Call.ctx]
  · simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith, updateReg, Call.io]
  · rw [← (regs_mn hv).1]
    simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith, updateReg]
  · simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith, updateReg, Cpu.slot,
      (regs_mn hv).2]
  · simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith, updateReg, Cpu.slot,
      (regs_mn hv).2]
    rw [setcc_movzx, bit]
    rfl

/-- The state at 0x034, abstracted: later steps never unfold it. -/
private structure Pre (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x34
  r8 : s.r .r8 = a.ctx
  r9 : s.r .r9 = a.io
  r11 : s.r .r11 = w a.m
  rcx : s.r .rcx = w a.n
  r10 : s.r .r10 = w 1

private theorem prologue {a : Call} (hv : valid layout a = true) :
    ∃ s, Path layout a 1 (entry layout a) s ∧ Pre a s := by
  have p := Path.step (advance_some (L := layout) (a := a) (s := entry layout a) (pc := 0) rfl rfl rfl
    (by rw [tick000]; exact pro_ok hv))
  rw [tick000] at p
  obtain ⟨r8, r9, r11, rcx, r10⟩ := pro_regs hv
  exact ⟨pro a, p, pro_frame hv, rfl, r8, r9, r11, rcx, r10⟩

/-! ### 0x034: the bounds guard -/

/-- Facts kept from the guard up to the pattern-length branches. -/
private structure Early (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x57
  r8 : s.r .r8 = a.ctx
  r9 : s.r .r9 = a.io
  r11 : s.r .r11 = w a.m

private theorem guard {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Pre a s) :
    ∃ t, Path layout a 1 s t ∧ Early a t := by
  have hm := m_lt hv
  have hn := n_lt hv
  have hmn := (valid_extent hv).2.2.1
  have ob : evalCond .eq (flagsOfTest ((s.r .r10) &&& ((((s.r .rax) &&& 0xffffffffffffff00#64) |||
      BitVec.ofNat 64 (evalCond .ule (flagsOfSub (s.r .r11) (s.r .rcx))).toNat) &&& 255#64))) =
      false := by
    rw [h.r10, h.r11, h.rcx, setcc_movzx, ule_w (by omega) (by omega), decide_eq_true hmn]
    decide
  obtain ⟨t, p, pc, ok, live, -, -, -, regs, -, -, keep, scr⟩ :=
    run_guard h.bp h.sp h.ok h.live h.pc ob
  exact ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc,
    (regs .r8 (by decide)).trans h.r8, (regs .r9 (by decide)).trans h.r9,
    (regs .r11 (by decide)).trans h.r11⟩

/-! ### The empty pattern returns the text length -/

private theorem empty {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Early a s)
    (hm : a.m = 0) : ∃ t, Path layout a 2 s t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have ob : evalCond .ne (flagsOfSub (s.r .r11) 0x0#64) = false := by rw [h.r11, hm]; decide
  obtain ⟨t, p, pc, ok, live, -, regs, -, s176, keep, scr⟩ :=
    run_empty h.bp h.sp h.ok h.live h.pc h.n.isSome ob
  refine ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, ?_⟩
  have x0 : a.x = [] := List.eq_nil_of_length_eq_zero (by omega)
  show t.stack 176 = _
  rw [s176, h.n.val, x0, nil_D, hy]

/-! ### Pointers: the call header gives both offsets -/

private theorem ld_xo {a : Call} {s : Cpu} (h : Early a s) :
    loadHeap a s (s.r .r8) false = some (w a.xo) := by
  rw [h.r8]; exact readXo a s

private theorem ld_yo {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Early a s) :
    loadHeap a s ((s.r .r8) + 0x8#64) false = some (w a.yo) := by
  rw [h.r8]; exact readYo hv s

/-! ### One pattern byte: scan the text for it (0x0a4) -/

/-- At 0x0a4 after \`j\` text bytes without a hit. -/
private structure Scan (a : Call) (x0 : UInt8) (j : Nat) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0xa4
  le : j ≤ a.n
  ctr : s.r .r8 = w j
  flag : s.r .r12 = 0
  pat : s.r .r13 = byteW x0
  yb : Has s 96 a.yptr
  miss : ∀ i b, i < j → a.y[i]? = some b → b ≠ x0

private theorem one_start {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Early a s)
    (hm : a.m = 1) {x0 : UInt8} (hx : a.x[0]? = some x0) :
    ∃ t, Path layout a 3 s t ∧ Scan a x0 0 t := by
  have ld2 : loadHeap a s ((s.r .r9) + w a.xo) true = some (byteW x0) := by
    have := readX hv s hx
    rwa [show a.xptr + w 0 = a.io + w a.xo by simp [Call.xptr, w], ← h.r9] at this
  have ob0 : evalCond .ne (flagsOfSub (s.r .r11) 0x0#64) = true := by rw [h.r11, hm]; decide
  have ob1 : evalCond .ne (flagsOfSub (s.r .r11) 0x1#64) = false := by rw [h.r11, hm]; decide
  obtain ⟨t, p, pc, ok, live, -, -, r8, -, r12, r13, regs, -, s144, keep, scr⟩ :=
    run_one h.bp h.sp h.ok h.live h.pc (ld_xo h) (ld_yo hv h) ld2 ob0 ob1
  refine ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, Nat.zero_le _, r8, r12, r13, ?_,
    fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  show t.stack 144 = _
  rw [s144, h.r9]; rfl

private theorem scan_load {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} {b : UInt8}
    (hv : valid layout a = true) (h : Scan a x0 j s) (hb : a.y[j]? = some b) :
    loadHeap a s ((s.slot 96) + (s.r .r8)) true = some (byteW b) := by
  rw [h.yb.val, h.ctr]; exact readY hv s hb

private theorem scan_bit {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} {b : UInt8} (h : Scan a x0 j s) :
    (((s.r .rax) &&& 0xffffffffffffff00#64) |||
      BitVec.ofNat 64 (evalCond .eq (flagsOfSub (byteW b) (s.r .r13))).toNat) &&& 255#64 =
      w (b == x0).toNat := by
  rw [h.pat, eqbit_byte, setcc_movzx]

private theorem scan_more {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} (hv : valid layout a = true)
    (h : Scan a x0 j s) (lt : j < a.n) :
    evalCond .uge (flagsOfSub (s.r .r8) (s.slot 88)) = false := by
  have := n_lt hv
  rw [h.ctr, h.n.val, uge_w (by omega) (by omega)]; simp; omega

/-- One compared text byte: a hit, or the next byte. -/
private theorem scan_step {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} (hv : valid layout a = true)
    (hm : a.x = [x0]) (h : Scan a x0 j s) (lt : j < a.n) :
    (∃ t, Path layout a 3 s t ∧ Exiting a t (w (D a.x a.y))) ∨
      (∃ t, Path layout a 3 s t ∧ Scan a x0 (j+1) t) := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have ld := scan_load hv h hb
  by_cases e : b = x0
  · left
    have ob1 : evalCond .ne (flagsOfTest ((((s.r .rax) &&& 0xffffffffffffff00#64) |||
        BitVec.ofNat 64 (evalCond .eq (flagsOfSub (byteW b) (s.r .r13))).toNat) &&& 255#64)) =
        true := by rw [scan_bit h, test_bit]; simp [e]
    obtain ⟨t, p, pc, ok, live, -, -, -, -, -, -, regs, s176, keep, scr⟩ :=
      run_hit h.bp h.sp h.ok h.live h.pc h.n.isSome h.yb.isSome ld (scan_more hv h lt) ob1
    refine ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, ?_⟩
    obtain ⟨c, ys, hys⟩ : ∃ c ys, a.y = c :: ys := by
      cases e' : a.y with
      | nil => rw [e'] at hb; cases hb
      | cons c ys => exact ⟨c, ys, rfl⟩
    have hit : a.y.any (· == x0) = true :=
      List.any_eq_true.mpr ⟨x0, List.mem_of_getElem? (e ▸ hb), by simp⟩
    show t.stack 176 = _
    rw [s176, scan_bit h, h.n.val, hm, hys, ← one_eq, one, ← hys, hit, hy, show (b == x0) = true by
      simp [e]]
    have := n_lt hv
    apply congrArg some
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, toNat_w (show a.n < 2^64 by omega), Bool.toNat_true,
      toNat_w (show 1 < 2^64 by decide)]
    rw [toNat_w (by omega)]
    omega
  · right
    have ob1 : evalCond .ne (flagsOfTest ((((s.r .rax) &&& 0xffffffffffffff00#64) |||
        BitVec.ofNat 64 (evalCond .eq (flagsOfSub (byteW b) (s.r .r13))).toNat) &&& 255#64)) =
        false := by rw [scan_bit h, test_bit]; simp [e]
    obtain ⟨t, p, pc, ok, live, -, -, -, r8, -, -, r12, regs, keep, scr⟩ :=
      run_scan h.bp h.sp h.ok h.live h.pc h.n.isSome h.yb.isSome ld (scan_more hv h lt) ob1
    refine ⟨t, p, ⟨h.toFrame.run ok live regs keep (by rw [scr]), pc, by omega, ?_, ?_,
      (regs .r13 (by decide)).trans h.pat, h.yb.run keep, ?_⟩⟩
    · rw [r8, h.ctr, w_succ]
    · rw [r12, scan_bit h, show (b == x0) = false by simp [e]]; rfl
    · intro i c hi hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt' | rfl
      · exact h.miss i c lt' hc
      · rw [hb] at hc; cases hc; exact e

/-- The end of the text without a hit. -/
private theorem scan_end {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} (hv : valid layout a = true)
    (hm : a.x = [x0]) (h : Scan a x0 j s) (done : a.n ≤ j) :
    ∃ t, Path layout a 2 s t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨hxl, hy, hmn, -⟩ := valid_extent hv
  have := n_lt hv
  have ob : evalCond .uge (flagsOfSub (s.r .r8) (s.slot 88)) = true := by
    rw [h.ctr, h.n.val, uge_w (by have := h.le; omega) (by omega)]; simp [done]
  obtain ⟨t, p, pc, ok, live, -, -, regs, s176, keep, scr⟩ :=
    run_miss h.bp h.sp h.ok h.live h.pc h.n.isSome ob
  refine ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, ?_⟩
  obtain ⟨c, ys, hys⟩ : ∃ c ys, a.y = c :: ys := by
    cases e' : a.y with
    | nil => rw [e'] at hy; rw [hm] at hxl; simp at hy hxl; omega
    | cons c ys => exact ⟨c, ys, rfl⟩
  have none : a.y.any (· == x0) = false := by
    rw [List.any_eq_false]
    intro b mem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    have lt : i < j := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
    simpa using h.miss i b lt hi
  show t.stack 176 = _
  rw [s176, h.flag, h.n.val, hm, hys, ← one_eq, one, ← hys, none, hy]
  simp [w]

private theorem scan_run {a : Call} {x0 : UInt8} (hv : valid layout a = true) (hm : a.x = [x0]) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Scan a x0 j s →
      ∃ t, Path layout a (3 * r + 2) s t ∧ Exiting a t (w (D a.x a.y))
  | 0, j, s, hr, h => by
    obtain ⟨t, p, f⟩ := scan_end hv hm h (by omega)
    exact ⟨t, p.mono (by omega), f⟩
  | r+1, j, s, hr, h => by
    rcases scan_step hv hm h (by omega) with ⟨t, p, f⟩ | ⟨t, p, h'⟩
    · exact ⟨t, p.mono (by omega), f⟩
    · obtain ⟨u, q, f⟩ := scan_run hv hm r (j+1) t (by omega) h'
      exact ⟨u, (p.cat q).mono (by omega), f⟩

/-! ### Two or more pattern bytes: pointers, then \`Setup\` -/

private theorem setup {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Early a s)
    (hm : 2 ≤ a.m) : ∃ t, Path layout a 2 s t ∧ Setup a t := by
  have ob0 : evalCond .ne (flagsOfSub (s.r .r11) 0x0#64) = true := by
    rw [h.r11, ne_w (by have := m_lt hv; omega) (by decide)]; simp; omega
  have ob1 : evalCond .ne (flagsOfSub (s.r .r11) 0x1#64) = true := by
    rw [h.r11, ne_w (by have := m_lt hv; omega) (by decide)]; simp; omega
  obtain ⟨t, p, pc, ok, live, -, rbx, -, -, regs, -, s72, s144, keep, scr⟩ :=
    run_setup h.bp h.sp h.ok h.live h.pc (ld_xo h) (ld_yo hv h) ob0 ob1
  refine ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, hm,
    (regs .r11 (by decide)).trans h.r11, by rw [rbx, h.r9]; rfl, ?_, ?_⟩
  · show t.stack 144 = _
    rw [s144, h.r9]; rfl
  · show t.stack 72 = _
    rw [s72, h.r8]; rfl

/-! ### Epilogue (0x87d) -/

theorem exit_run {a : Call} {s : Cpu} {v : W} (hv : valid layout a = true) (h : Exiting a s v) :
    ∃ t, NobleByteLev.Native.advance layout a s = some t ∧ restored a t = true ∧ t.r .rax = v ∧
      t.returned.isSome = true := by
  obtain ⟨h176, h8⟩ := sp_bounds hv
  have hf := h.toFrame
  have ret : s.stack 176 = some v := h.ret
  have sp : s.r .rsp = a.sp - w 176 := hf.sp
  have k1 : a.sp.toNat - (18446744073709551440 + a.sp.toNat + 128) % 18446744073709551616 = 48 := by
    omega
  have k2 : a.sp.toNat - (18446744073709551440 + a.sp.toNat + 128 + 8) % 18446744073709551616 =
    40 := by omega
  have k3 : a.sp.toNat - (18446744073709551440 + a.sp.toNat + 128 + 8 + 8) % 18446744073709551616 =
    32 := by omega
  have k4 : a.sp.toNat - (18446744073709551440 + a.sp.toNat + 128 + 8 + 8 + 8) %
    18446744073709551616 = 24 := by omega
  have k5 : a.sp.toNat - (18446744073709551440 + a.sp.toNat + 128 + 8 + 8 + 8 + 8) %
    18446744073709551616 = 16 := by omega
  have k6 : a.sp.toNat - (18446744073709551440 + a.sp.toNat + 128 + 8 + 8 + 8 + 8 + 8) %
    18446744073709551616 = 8 := by omega
  have fin : a.sp - 176#64 + 128#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = a.sp := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add]
    omega
  have facts : (tick layout a 2173 s).ok = true ∧ restored a (tick layout a 2173 s) = true ∧
      (tick layout a 2173 s).r .rax = v ∧ (tick layout a 2173 s).returned.isSome = true := by
    rw [tick87d]
    simp [s87d, step, regOp, put, requireB, readSlot, inFrame, arith, Cpu.slot, updateReg, sp,
      hf.bp, hf.bx, hf.r12, hf.r13, hf.r14, hf.r15, hf.rbp, hf.ok, ret, BitVec.toNat_sub,
      BitVec.toNat_add, evalAluOp, w, k1, k2, k3, k4, k5, k6, fin, restored, endPC]
  exact ⟨_, advance_some h.pc hf.ok hf.live facts.1, facts.2⟩

/-! ### The three entry cases -/

theorem entry_zero {a : Call} (hv : valid layout a = true) (hm : a.m = 0) :
    ∃ t, Path layout a 4 (entry layout a) t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨s0, p0, h0⟩ := prologue hv
  obtain ⟨s1, p1, h1⟩ := guard hv h0
  obtain ⟨t, p2, h2⟩ := empty hv h1 hm
  exact ⟨t, (p0.cat p1).cat p2, h2⟩

theorem entry_one {a : Call} (hv : valid layout a = true) (hm : a.m = 1) :
    ∃ t, Path layout a (3 * a.n + 7) (entry layout a) t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨hlen, -, -, -⟩ := valid_extent hv
  obtain ⟨x0, hx⟩ : ∃ x0, a.x = [x0] := by
    cases e : a.x with
    | nil => rw [e] at hlen; simp at hlen; omega
    | cons x0 xs =>
      cases xs with
      | nil => exact ⟨x0, rfl⟩
      | cons _ _ => rw [e] at hlen; simp at hlen; omega
  obtain ⟨s0, p0, h0⟩ := prologue hv
  obtain ⟨s1, p1, h1⟩ := guard hv h0
  obtain ⟨s2, p2, h2⟩ := one_start hv h1 hm (x0 := x0) (by rw [hx]; rfl)
  obtain ⟨t, p3, h3⟩ := scan_run hv hx (a.n - 0) 0 s2 rfl h2
  exact ⟨t, (((p0.cat p1).cat p2).cat p3).mono (by omega), h3⟩

theorem entry_setup {a : Call} (hv : valid layout a = true) (hm : 2 ≤ a.m) :
    ∃ t, Path layout a 4 (entry layout a) t ∧ Setup a t := by
  obtain ⟨s0, p0, h0⟩ := prologue hv
  obtain ⟨s1, p1, h1⟩ := guard hv h0
  obtain ⟨t, p2, h2⟩ := setup hv h1 hm
  exact ⟨t, (p0.cat p1).cat p2, h2⟩

end NobleByteLev.Myers.Reg
