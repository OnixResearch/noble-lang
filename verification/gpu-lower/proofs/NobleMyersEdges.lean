import NobleMyersFrame

/-!
Prologue, the two early exits (no pattern byte, one pattern byte), the handoff
to `Setup` for two or more pattern bytes, and the epilogue.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Facts about the call -/

private theorem sp_bounds {a : Call} (hv : valid layout a = true) :
    160 ≤ a.sp.toNat ∧ a.sp.toNat + 8 < 2^64 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  simp only [Layout.frame, layout_locals] at hv
  omega

private theorem regs_mn {a : Call} (hv : valid layout a = true) :
    a.regs .rdx = w a.m ∧ a.regs .rcx = w a.n := by
  obtain ⟨hm, hn⟩ := valid_regs hv
  obtain ⟨-, -, -, hb⟩ := valid_extent hv
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [toNat_w (by omega)] <;> assumption

private theorem byteW_inj {x y : UInt8} (h : byteW x = byteW y) : x = y := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  rw [byteW_w, byteW_w] at h
  have := congrArg BitVec.toNat h
  rw [toNat_w (by omega), toNat_w (by omega)] at this
  exact UInt8.toNat_inj.mp this

private theorem byteW_beq (x y : UInt8) : (byteW x == byteW y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨byteW_inj, fun h => h ▸ rfl⟩

/-! ### Prologue (0x000) -/

private def pro (a : Call) : Cpu := s000 a (entry layout a)

private theorem pro_pc (a : Call) : (pro a).pc = 54 := rfl

private theorem pro_rsp {a : Call} (hv : valid layout a = true) :
    (pro a).r .rsp = a.sp - w 160 := by
  obtain ⟨h160, -⟩ := sp_bounds hv
  show evalAluOp .sub (a.regs .rsp - 8 - 8 - 8 - 8 - 8 - 8) ((0x70#8).signExtend 64) = a.sp - w 160
  apply BitVec.eq_of_toNat_eq
  unfold Call.sp at h160
  simp [evalAluOp, w, BitVec.toNat_sub, Call.sp]
  omega

private theorem pro_rbp {a : Call} (hv : valid layout a = true) : (pro a).r .rbp = a.sp - 48 := by
  obtain ⟨h160, -⟩ := sp_bounds hv
  show a.regs .rsp - 8 - 8 - 8 - 8 - 8 - 8 = a.sp - 48
  apply BitVec.eq_of_toNat_eq
  unfold Call.sp at h160
  simp [BitVec.toNat_sub, Call.sp]
  omega

private theorem pro_ok {a : Call} (hv : valid layout a = true) : (pro a).ok = true := by
  obtain ⟨h160, h8⟩ := sp_bounds hv
  unfold Call.sp at h160 h8
  simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, inFrame, arith, Layout.frame,
    Call.sp, Cpu.slot, updateReg, BitVec.toNat_sub]
  refine ⟨by omega, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_sub, evalAluOp, w] <;> omega

private theorem pro_stack {a : Call} (hv : valid layout a = true) (k : Nat) :
    (pro a).stack k =
      if k = 144 then some (a.regs .rcx) else if k = 64 then some (a.regs .rdx)
      else if k = 48 then some (a.regs .rbp) else if k = 40 then some (a.regs .r15)
      else if k = 32 then some (a.regs .r14) else if k = 24 then some (a.regs .r13)
      else if k = 16 then some (a.regs .r12) else if k = 8 then some (a.regs .rbx) else none := by
  obtain ⟨h160, h8⟩ := sp_bounds hv
  unfold Call.sp at h160 h8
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
    show (pro a).stack 144 = some (w a.n)
    rw [pro_stack hv, (regs_mn hv).2]
    rfl

private theorem pro_m {a : Call} (hv : valid layout a = true) : Has (pro a) 16 (w a.m) := by
  show (pro a).stack 64 = some (w a.m)
  rw [pro_stack hv, (regs_mn hv).1]
  rfl

private theorem pro_rdi (a : Call) : (pro a).r .rdi = a.ctx := by
  simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith, updateReg, Call.ctx]

private theorem pro_rsi (a : Call) : (pro a).r .rsi = a.io := by
  simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith, updateReg, Call.io]

private theorem ule_true {x : W} {k : Nat} (h : x.toNat ≤ k) (hk : k < 2^64) :
    (decide (x.toNat < k) || x == BitVec.ofNat 64 k) = true := by
  by_cases lt : x.toNat < k
  · simp [lt]
  · have : x = BitVec.ofNat 64 k := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hk]; omega)
    simp [this]

private theorem pro_fall {a : Call} (hv : valid layout a = true) :
    evalCond .eq (flagsOfTest (evalAluOp .band ((pro a).r .r9) (((pro a).r .rax) &&& 255#64))) =
      false := by
  obtain ⟨hm, hn⟩ := regs_mn hv
  obtain ⟨-, -, hmn, hnb⟩ := valid_extent hv
  have hle : (a.regs .rcx).toNat ≤ 1073741823 := by rw [hn, toNat_w (by omega)]; exact hnb
  have hmn' : (a.regs .rdx).toNat ≤ (a.regs .rcx).toNat := by
    rw [hm, hn, toNat_w (by omega), toNat_w (by omega)]; exact hmn
  simp [pro, s000, entry, step, regOp, put, requireB, save, readSlot, arith, Cpu.slot, updateReg,
    evalCond, flagsOfSub, flagsOfTest, evalAluOp]
  rw [setcc_movzx, setcc_movzx, ule_true hle (by decide)]
  have b2 : (decide ((a.regs .rdx).toNat < (a.regs .rcx).toNat) || a.regs .rdx == a.regs .rcx) =
      true := by
    have := ule_true hmn' (a.regs .rcx).isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [b2]
  decide

/-! ### 0x036 and 0x054: the guard and the empty pattern -/

/-- The prologue state, abstracted: later steps never unfold it. -/
private structure Pre (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 54
  m : Has s 16 (w a.m)
  rdi : s.r .rdi = a.ctx
  rsi : s.r .rsi = a.io
  fall : evalCond .eq (flagsOfTest (evalAluOp .band (s.r .r9) ((s.r .rax) &&& 255#64))) = false

private theorem prologue {a : Call} (hv : valid layout a = true) :
    ∃ s, Path layout a 1 (entry layout a) s ∧ Pre a s := by
  have p := Path.step (advance_some (L := layout) (a := a) (s := entry layout a) (pc := 0) rfl rfl rfl
    (by rw [tick000]; exact pro_ok hv))
  rw [tick000] at p
  exact ⟨pro a, p, pro_frame hv, pro_pc a, pro_m hv, pro_rdi a, pro_rsi a, pro_fall hv⟩

/-- Facts kept from the prologue up to 0x068. -/
private structure Early (a : Call) (s : Cpu) : Prop extends Frame a s where
  m : Has s 16 (w a.m)
  rdi : s.r .rdi = a.ctx
  rsi : s.r .rsi = a.io

private theorem early036 {a : Call} {s : Cpu} (h : Pre a s) :
    Path layout a 1 s (j036 a s) ∧ (j036 a s).pc = 84 ∧ Early a (j036 a s) := by
  have t := tick036_fall a s h.fall
  have ok : (j036 a s).ok = true := by
    rw [j036_eq]
    simp [s036_ok, h.ok, h.inFrame (d := 88) (by decide) (by decide) (by decide)]
  have p := step1 h.toFrame h.pc (by rw [t]; exact ok)
  rw [t] at p
  refine ⟨p, rfl, ⟨h.carry ok (s036_returned a s) ?_ ?_ ?_ (by rw [j036_eq, s036_scratch]), ?_, ?_,
    ?_⟩⟩
  · exact s036_keep a s .rsp (by decide) (by decide) (by decide)
  · exact s036_keep a s .rbp (by decide) (by decide) (by decide)
  · intro k _ hk; exact s036_stack_keep a s k (by omega)
  · exact (s036_stack_keep a s 64 (by decide)).trans h.m
  · exact (s036_keep a s .rdi (by decide) (by decide) (by decide)).trans h.rdi
  · exact (s036_keep a s .rsi (by decide) (by decide) (by decide)).trans h.rsi

private theorem m_slot {a : Call} {s : Cpu} (e : Early a s) : s.stack 64 = some (w a.m) := e.m

private theorem ok054 {a : Call} {s : Cpu} (e : Early a s) : (j054 a s).ok = true := by
  rw [j054_eq]
  simp [s054_ok, e.ok, e.inFrame (d := 16) (by decide) (by decide) (by decide), m_slot e]

private theorem early054 {a : Call} {s : Cpu} (e : Early a s) : Early a (j054 a s) :=
  ⟨e.carry (ok054 e) (s054_returned a s) (by rw [j054_eq, s054_regs]) (by rw [j054_eq, s054_regs])
    (fun _ _ _ => by rw [j054_eq, s054_stack]) (by rw [j054_eq, s054_scratch]),
    (by show (j054 a s).stack 64 = _; rw [j054_eq, s054_stack]; exact e.m),
    (by rw [j054_eq, s054_regs]; exact e.rdi), (by rw [j054_eq, s054_regs]; exact e.rsi)⟩

private theorem m_lt {a : Call} (hv : valid layout a = true) : a.m < 2^64 := by
  obtain ⟨-, -, hmn, hb⟩ := valid_extent hv
  omega

private theorem n_lt {a : Call} (hv : valid layout a = true) : a.n < 2^64 := by
  obtain ⟨-, -, -, hb⟩ := valid_extent hv
  omega

private theorem setup_of {a : Call} {s : Cpu} (f : Frame a s) (hm : 2 ≤ a.m) (m : Has s 16 (w a.m))
    (y : s.stack 104 = some a.yptr) (r10 : s.r .r10 = a.xptr) (r15 : s.r .r15 = a.base) :
    Setup a {s with pc := 202} :=
  ⟨with_pc f 202, rfl, hm, m, y, r10, r15⟩

/-- 0x054 with the empty pattern falls through to 0x05b. -/
private theorem zero054 {a : Call} {s : Cpu} (hv : valid layout a = true) (e : Early a s)
    (pc : s.pc = 84) (hm : a.m = 0) :
    Path layout a 1 s (j054 a s) ∧ Early a (j054 a s) ∧ (j054 a s).pc = 91 := by
  have t : tick layout a 84 s = j054 a s := tick054_fall a s (by
    rw [e.m.val, ne_w (m_lt hv) (by decide)]; simp [hm])
  have p := step1 e.toFrame pc (by rw [t]; exact ok054 e)
  rw [t] at p
  exact ⟨p, early054 e, rfl⟩

/-- 0x054 with a nonempty pattern jumps to 0x068. -/
private theorem some054 {a : Call} {s : Cpu} (hv : valid layout a = true) (e : Early a s)
    (pc : s.pc = 84) (hm : 1 ≤ a.m) :
    ∃ t, Path layout a 1 s t ∧ Early a t ∧ t.pc = 104 := by
  have t : tick layout a 84 s = {j054 a s with pc := 104} := tick054_taken a s (by
    rw [e.m.val, ne_w (m_lt hv) (by decide)]; simp; omega)
  have p := step1 e.toFrame pc (by rw [t]; exact ok054 e)
  rw [t] at p
  have e' := early054 e
  exact ⟨_, p, ⟨with_pc e'.toFrame 104, e'.m, e'.rdi, e'.rsi⟩, rfl⟩

/-- 0x05b: the empty pattern returns the text length. -/
private theorem empty05b {a : Call} {s : Cpu} (hv : valid layout a = true) (e : Early a s)
    (pc : s.pc = 91) (hm : a.m = 0) :
    ∃ t, Path layout a 1 s t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨hx, hy, -, -⟩ := valid_extent hv
  have n144 : s.stack 144 = some (w a.n) := e.n
  have ok : (s05b a s).ok = true := by
    simp [s05b_ok, e.ok, e.inFrame (d := 96) (by decide) (by decide) (by decide),
      e.inFrame (d := 88) (by decide) (by decide) (by decide), n144]
  have p := step1 e.toFrame pc (by rw [tick05b]; exact ok)
  rw [tick05b] at p
  have f : Frame a (s05b a s) := e.carry ok (s05b_returned a s) (s05b_keep a s .rsp (by decide))
    (s05b_keep a s .rbp (by decide)) (fun k _ hk => s05b_stack_keep a s k (by omega))
    (by rw [s05b_scratch])
  refine ⟨_, p, with_pc f 1898, rfl, ?_⟩
  have x0 : a.x = [] := List.eq_nil_of_length_eq_zero (by omega)
  show (s05b a s).stack 136 = some (w (D a.x a.y))
  rw [s05b_slot136, e.n.val, x0, nil_D, hy]

/-! ### 0x068: pointers, then one pattern byte or the setup -/

private theorem readYo' {a : Call} (hv : valid layout a = true) (s : Cpu) :
    loadHeap a s (a.ctx + 0x8#64) false = some (w a.yo) := readYo hv s

private theorem ok068 {a : Call} {s : Cpu} (hv : valid layout a = true) (e : Early a s) :
    (j068 a s).ok = true := by
  rw [j068_eq]
  simp only [s068_ok, e.ok, e.rdi, readXo, readYo' hv, Option.isSome_some, Bool.and_true,
    e.inFrame (d := 56) (by decide) (by decide) (by decide),
    e.inFrame (d := 16) (by decide) (by decide) (by decide), m_slot e]

private theorem regs068 {a : Call} {s : Cpu} (hv : valid layout a = true) (e : Early a s) :
    (j068 a s).r .r10 = a.xptr ∧ (j068 a s).r .r15 = a.base ∧
      (j068 a s).stack 104 = some a.yptr := by
  refine ⟨?_, ?_, ?_⟩
  · rw [j068_eq, s068_r10, e.rdi, e.rsi, readXo]; rfl
  · rw [j068_eq, s068_r15, e.rdi]; rfl
  · rw [j068_eq, s068_slot104, e.rdi, e.rsi, readYo' hv]; rfl

private theorem frame068 {a : Call} {s : Cpu} (hv : valid layout a = true) (e : Early a s) :
    Frame a (j068 a s) :=
  e.carry (ok068 hv e) (by rw [j068_eq, s068_returned])
    (by rw [j068_eq, s068_keep a s .rsp (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by rw [j068_eq, s068_keep a s .rbp (by decide) (by decide) (by decide) (by decide) (by decide)])
    (fun k _ hk => by rw [j068_eq, s068_stack_keep a s k (by omega)]) (by rw [j068_eq, s068_scratch])

private theorem m068 {a : Call} {s : Cpu} (e : Early a s) : Has (j068 a s) 16 (w a.m) := by
  show (j068 a s).stack 64 = _
  rw [j068_eq, s068_stack_keep a s 64 (by decide)]
  exact e.m

private theorem setup068 {a : Call} {s : Cpu} (hv : valid layout a = true) (e : Early a s)
    (pc : s.pc = 104) (hm : 2 ≤ a.m) :
    ∃ t, Path layout a 1 s t ∧ Setup a t := by
  have t : tick layout a 104 s = {j068 a s with pc := 202} := tick068_taken a s (by
    rw [e.m.val, ne_w (m_lt hv) (by decide)]; simp; omega)
  obtain ⟨r10, r15, y⟩ := regs068 hv e
  have p := step1 e.toFrame pc (by rw [t]; exact ok068 hv e)
  rw [t] at p
  exact ⟨_, p, setup_of (frame068 hv e) hm (m068 e) y r10 r15⟩

/-! ### One pattern byte: scan the text for it (0x088 .. 0x0ba) -/

/-- At 0x091 after \`j\` text bytes without a hit. -/
private structure Scan (a : Call) (x0 : UInt8) (j : Nat) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 145
  le : j ≤ a.n
  r11 : s.r .r11 = w j
  rdi : s.r .rdi = 0
  rsi : s.r .rsi = byteW x0
  yb : Has s 56 a.yptr
  miss : ∀ i b, i < j → a.y[i]? = some b → b ≠ x0

/-- At 0x0ba with the hit flag in rdi. -/
private structure Found (a : Call) (x0 : UInt8) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 186
  rdi : s.r .rdi = w (a.y.any (· == x0)).toNat

private theorem start088 {a : Call} {s : Cpu} (hv : valid layout a = true) (e : Early a s)
    (pc : s.pc = 104) (hm : a.m = 1) (x0 : UInt8) (hx : a.x[0]? = some x0) :
    ∃ t, Path layout a 2 s t ∧ Scan a x0 0 t := by
  have t : tick layout a 104 s = j068 a s := tick068_fall a s (by
    rw [e.m.val, ne_w (m_lt hv) (by decide)]; simp [hm])
  obtain ⟨r10, -, y⟩ := regs068 hv e
  have f := frame068 hv e
  have load : loadHeap a (j068 a s) ((j068 a s).r .r10) true = some (byteW x0) := by
    rw [r10, show a.xptr = a.xptr + w 0 by simp [w]]
    exact readX hv _ hx
  have ok : (s088 a (j068 a s)).ok = true := by simp [s088_ok, f.ok, load]
  have p1 := step1 e.toFrame pc (by rw [t]; exact ok068 hv e)
  rw [t] at p1
  have p2 := step1 f (show (j068 a s).pc = 136 by rw [j068_eq, s068_pc]) (by rw [tick088]; exact ok)
  rw [tick088] at p2
  refine ⟨_, p1.cat p2, f.carry ok (s088_returned a _)
    (s088_keep a _ .rsp (by decide) (by decide) (by decide))
    (s088_keep a _ .rbp (by decide) (by decide) (by decide)) (fun _ _ _ => by rw [s088_stack])
    (by rw [s088_scratch]), rfl,
    by omega, by rw [s088_r11], by rw [s088_rdi]; rfl, by rw [s088_rsi, load]; rfl, ?_,
    fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  show (s088 a (j068 a s)).stack 104 = _
  rw [s088_stack]; exact y

private theorem none_hit {a : Call} {x0 : UInt8} (hy : a.y.length = a.n)
    (miss : ∀ i b, i < a.n → a.y[i]? = some b → b ≠ x0) : a.y.any (· == x0) = false := by
  rw [List.any_eq_false]
  intro b mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have lt : i < a.n := by rw [← hy]; exact (List.getElem?_eq_some_iff.mp hi).1
  simpa using miss i b lt hi

private theorem hit_some {a : Call} {x0 : UInt8} {j : Nat} (hj : a.y[j]? = some x0) :
    a.y.any (· == x0) = true :=
  List.any_eq_true.mpr ⟨x0, List.mem_of_getElem? hj, by simp⟩

private theorem eqbit_byte (x y : UInt8) :
    evalCond .eq (flagsOfSub (byteW x) (byteW y)) = (x == y) := by
  simp only [evalCond, flagsOfSub]
  exact byteW_beq x y

private theorem test_bit (c : Bool) : evalCond .ne (flagsOfTest (w c.toNat)) = c := by
  cases c <;> decide

private theorem ok091 {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} (h : Scan a x0 j s) :
    (j091 a s).ok = true := by
  have n144 : s.stack 144 = some (w a.n) := h.n
  rw [j091_eq]
  simp [s091_ok, h.ok, h.inFrame (d := 96) (by decide) (by decide) (by decide), n144]

private theorem frame091 {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} (h : Scan a x0 j s) :
    Frame a (j091 a s) :=
  h.carry (ok091 h) (by rw [j091_eq, s091_returned]) (by rw [j091_eq, s091_keep a s .rsp (by decide)])
    (by rw [j091_eq, s091_keep a s .rbp (by decide)]) (fun _ _ _ => by rw [j091_eq, s091_stack])
    (by rw [j091_eq, s091_scratch])

/-- The end of the text without a hit. -/
private theorem scan_end {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} (hv : valid layout a = true)
    (h : Scan a x0 j s) (done : a.n ≤ j) : ∃ t, Path layout a 1 s t ∧ Found a x0 t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 96)) = true := by
    rw [h.r11, h.n.val, uge_w (by have := h.le; have := n_lt hv; omega) (n_lt hv)]; simp [done]
  have t := tick091_taken a s cond
  have p := step1 h.toFrame h.pc (by rw [t]; exact ok091 h)
  rw [t] at p
  refine ⟨_, p, with_pc (frame091 h) 186, rfl, ?_⟩
  show (j091 a s).r .rdi = _
  rw [j091_eq, s091_keep a s .rdi (by decide), h.rdi,
    none_hit hy (fun i b hi => h.miss i b (by have := h.le; omega))]
  rfl

private theorem load09a {a : Call} {x0 b : UInt8} {j : Nat} {s : Cpu} (hv : valid layout a = true)
    (h : Scan a x0 j s) (hb : a.y[j]? = some b) :
    loadHeap a (j091 a s) ((j091 a s).slot 56 + (j091 a s).r .r11) true = some (byteW b) := by
  have r11 : (j091 a s).r .r11 = w j := by rw [j091_eq, s091_keep a s .r11 (by decide)]; exact h.r11
  have s56 : (j091 a s).slot 56 = a.yptr := by
    show ((j091 a s).stack (48 + 56)).getD 0 = _
    rw [j091_eq, s091_stack]; exact h.yb.val
  rw [r11, s56]
  exact readY hv _ hb

private theorem ok09a {a : Call} {x0 b : UInt8} {j : Nat} {s : Cpu} (hv : valid layout a = true)
    (h : Scan a x0 j s) (hb : a.y[j]? = some b) : (j09a a (j091 a s)).ok = true := by
  have f := frame091 h
  have y' : (j091 a s).stack 104 = some a.yptr := by rw [j091_eq, s091_stack]; exact h.yb
  rw [j09a_eq]
  simp [s09a_ok, f.ok, f.inFrame (d := 56) (by decide) (by decide) (by decide), y', load09a hv h hb]

/-- One compared text byte: a hit, or the next byte. -/
private theorem scan_step {a : Call} {x0 : UInt8} {j : Nat} {s : Cpu} (hv : valid layout a = true)
    (h : Scan a x0 j s) (lt : j < a.n) :
    (∃ t, Path layout a 2 s t ∧ Found a x0 t) ∨ (∃ t, Path layout a 3 s t ∧ Scan a x0 (j+1) t) := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  obtain ⟨b, hb⟩ : ∃ b, a.y[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 96)) = false := by
    rw [h.r11, h.n.val, uge_w (by have := n_lt hv; omega) (n_lt hv)]; simp; omega
  have f := frame091 h
  have t1 := tick091_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok091 h)
  rw [t1] at p1
  have ok2 := ok09a hv h hb
  have rsi : (j091 a s).r .rsi = byteW x0 := by
    rw [j091_eq, s091_keep a s .rsi (by decide)]; exact h.rsi
  have bit : ((((j091 a s).r .rax) &&& 0xffffffffffffff00#64) ||| BitVec.ofNat 64 (evalCond .eq
      (flagsOfSub ((loadHeap a (j091 a s) (((j091 a s).slot 56) + ((j091 a s).r .r11)) true).getD 0)
        ((j091 a s).r .rsi))).toNat) &&& 255#64 = w (b == x0).toNat := by
    rw [load09a hv h hb, rsi, Option.getD_some, eqbit_byte]
    exact setcc_movzx _ _
  have f2 : Frame a (j09a a (j091 a s)) := f.carry ok2 (by rw [j09a_eq, s09a_returned])
    (by rw [j09a_eq, s09a_keep a _ .rsp (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by rw [j09a_eq, s09a_keep a _ .rbp (by decide) (by decide) (by decide) (by decide) (by decide)])
    (fun _ _ _ => by rw [j09a_eq, s09a_stack]) (by rw [j09a_eq, s09a_scratch])
  have rdi2 : (j09a a (j091 a s)).r .rdi = w (b == x0).toNat := by
    rw [j09a_eq, s09a_rdi, bit]
  by_cases e : b = x0
  · left
    have t2 := tick09a_taken a (j091 a s) (by rw [bit, test_bit]; simp [e])
    have p2 := step1 f (show (j091 a s).pc = 154 by rw [j091_eq, s091_pc]) (by rw [t2]; exact ok2)
    rw [t2] at p2
    refine ⟨_, p1.cat p2, with_pc f2 186, rfl, ?_⟩
    show (j09a a (j091 a s)).r .rdi = _
    rw [rdi2, hit_some (e ▸ hb)]
    simp [e]
  · right
    have t2 := tick09a_fall a (j091 a s) (by rw [bit, test_bit]; simp [e])
    have p2 := step1 f (show (j091 a s).pc = 154 by rw [j091_eq, s091_pc]) (by rw [t2]; exact ok2)
    rw [t2] at p2
    have ok3 : (s0b5 a (j09a a (j091 a s))).ok = true := by rw [s0b5_ok]; exact ok2
    have t3 := tick0b5 a (j09a a (j091 a s))
    have p3 := step1 f2 (show (j09a a (j091 a s)).pc = 181 by rw [j09a_eq, s09a_pc])
      (by rw [t3, compact_ok]; exact ok3)
    rw [t3] at p3
    have f3 : Frame a (s0b5 a (j09a a (j091 a s))) := f2.carry ok3 (s0b5_returned a _)
      (s0b5_keep a _ .rsp (by decide)) (s0b5_keep a _ .rbp (by decide))
      (fun _ _ _ => by rw [s0b5_stack]) (by rw [s0b5_scratch])
    have r := (compact_preserves layout {s0b5 a (j09a a (j091 a s)) with pc := 145} 0 (by decide)
      (by decide)).1
    refine ⟨_, (p1.cat p2).cat p3, ⟨(with_pc f3 145).compact, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [r]
      show (s0b5 a (j09a a (j091 a s))).r .r11 = _
      rw [s0b5_r11, j09a_eq, s09a_keep a _ .r11 (by decide) (by decide) (by decide) (by decide)
        (by decide), j091_eq, s091_keep a s .r11 (by decide), h.r11]
      exact w_succ j
    · rw [r]
      show (s0b5 a (j09a a (j091 a s))).r .rdi = 0
      rw [s0b5_keep a _ .rdi (by decide), rdi2, show (b == x0) = false by simp [e]]
      rfl
    · rw [r]
      show (s0b5 a (j09a a (j091 a s))).r .rsi = _
      rw [s0b5_keep a _ .rsi (by decide), j09a_eq,
        s09a_keep a _ .rsi (by decide) (by decide) (by decide) (by decide) (by decide), rsi]
    · apply Has.compact _ (by decide) (by decide)
      show (s0b5 a (j09a a (j091 a s))).stack 104 = _
      rw [s0b5_stack, j09a_eq, s09a_stack, j091_eq, s091_stack]
      exact h.yb
    · intro i c hi hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt' | rfl
      · exact h.miss i c lt' hc
      · rw [hb] at hc; cases hc; exact e

private theorem scan_run {a : Call} {x0 : UInt8} (hv : valid layout a = true) :
    ∀ (r j : Nat) (s : Cpu), a.n - j = r → Scan a x0 j s →
      ∃ t, Path layout a (3 * r + 2) s t ∧ Found a x0 t
  | 0, j, s, hr, h => by
    obtain ⟨t, p, f⟩ := scan_end hv h (by omega)
    exact ⟨t, p.mono (by omega), f⟩
  | r+1, j, s, hr, h => by
    rcases scan_step hv h (by omega) with ⟨t, p, f⟩ | ⟨t, p, h'⟩
    · exact ⟨t, p.mono (by omega), f⟩
    · obtain ⟨u, q, f⟩ := scan_run hv r (j+1) t (by omega) h'
      exact ⟨u, (p.cat q).mono (by omega), f⟩

/-- 0x0ba: the text length minus the hit flag. -/
private theorem found0ba {a : Call} {x0 : UInt8} {s : Cpu} (hv : valid layout a = true)
    (h : Found a x0 s) (hm : a.m = 1) (hx : a.x = [x0]) :
    ∃ t, Path layout a 1 s t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨-, hy, hmn, -⟩ := valid_extent hv
  have n144 : s.stack 144 = some (w a.n) := h.n
  have ok : (s0ba a s).ok = true := by
    simp [s0ba_ok, h.ok, h.inFrame (d := 96) (by decide) (by decide) (by decide),
      h.inFrame (d := 88) (by decide) (by decide) (by decide), n144]
  have p := step1 h.toFrame h.pc (by rw [tick0ba]; exact ok)
  rw [tick0ba] at p
  have f : Frame a (s0ba a s) := h.carry ok (s0ba_returned a s) (s0ba_keep a s .rsp (by decide))
    (s0ba_keep a s .rbp (by decide)) (fun k _ hk => s0ba_stack_keep a s k (by omega))
    (by rw [s0ba_scratch])
  refine ⟨_, p, with_pc f 1898, rfl, ?_⟩
  obtain ⟨b, ys, hys⟩ : ∃ b ys, a.y = b :: ys := by
    cases e : a.y with
    | nil => rw [e] at hy; simp at hy; omega
    | cons b ys => exact ⟨b, ys, rfl⟩
  have hit : (a.y.any (· == x0)).toNat ≤ a.n := by
    cases (a.y.any (· == x0)) <;> simp <;> omega
  show (s0ba a s).stack 136 = some (w (D a.x a.y))
  rw [s0ba_slot136, h.n.val, h.rdi, hx, hys, ← one_eq, one, ← hys, hy]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := n_lt hv
  simp only [evalAluOp, BitVec.toNat_sub, toNat_w this]
  rw [toNat_w (by omega), toNat_w (by omega)]
  omega

/-! ### Epilogue (0x76a) -/

theorem exit_run {a : Call} {s : Cpu} {v : W} (hv : valid layout a = true) (h : Exiting a s v) :
    ∃ t, NobleByteLev.Native.advance layout a s = some t ∧ restored a t = true ∧ t.r .rax = v ∧
      t.returned.isSome = true := by
  obtain ⟨h160, h8⟩ := sp_bounds hv
  have hf := h.toFrame
  have ret : s.stack 136 = some v := h.ret
  have k1 : a.sp.toNat - (18446744073709551456 + a.sp.toNat + 112) % 18446744073709551616 = 48 := by
    omega
  have k2 : a.sp.toNat - (18446744073709551456 + a.sp.toNat + 112 + 8) % 18446744073709551616 =
    40 := by omega
  have k3 : a.sp.toNat - (18446744073709551456 + a.sp.toNat + 112 + 8 + 8) % 18446744073709551616 =
    32 := by omega
  have k4 : a.sp.toNat - (18446744073709551456 + a.sp.toNat + 112 + 8 + 8 + 8) %
    18446744073709551616 = 24 := by omega
  have k5 : a.sp.toNat - (18446744073709551456 + a.sp.toNat + 112 + 8 + 8 + 8 + 8) %
    18446744073709551616 = 16 := by omega
  have k6 : a.sp.toNat - (18446744073709551456 + a.sp.toNat + 112 + 8 + 8 + 8 + 8 + 8) %
    18446744073709551616 = 8 := by omega
  have fin : a.sp - 160#64 + 112#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = a.sp := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add]
    omega
  have facts : (tick layout a 1898 s).ok = true ∧ restored a (tick layout a 1898 s) = true ∧
      (tick layout a 1898 s).r .rax = v ∧ (tick layout a 1898 s).returned.isSome = true := by
    rw [tick76a]
    simp [s76a, step, regOp, put, requireB, readSlot, inFrame, arith, Cpu.slot, updateReg, hf.sp,
      hf.bp, hf.bx, hf.r12, hf.r13, hf.r14, hf.r15, hf.rbp, hf.ok, ret, BitVec.toNat_sub,
      BitVec.toNat_add, evalAluOp, w, k1, k2, k3, k4, k5, k6, fin, restored, endPC]
  exact ⟨_, advance_some h.pc hf.ok hf.live facts.1, facts.2⟩

/-! ### The three entry cases -/

theorem entry_zero {a : Call} (hv : valid layout a = true) (hm : a.m = 0) :
    ∃ t, Path layout a 4 (entry layout a) t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨s0, p0, h0⟩ := prologue hv
  obtain ⟨p1, pc1, e1⟩ := early036 h0
  obtain ⟨p2, e2, pc2⟩ := zero054 hv e1 pc1 hm
  obtain ⟨t, p3, h3⟩ := empty05b hv e2 pc2 hm
  exact ⟨t, ((p0.cat p1).cat p2).cat p3, h3⟩

theorem entry_one {a : Call} (hv : valid layout a = true) (hm : a.m = 1) :
    ∃ t, Path layout a (3 * a.n + 8) (entry layout a) t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨hlen, -, -, -⟩ := valid_extent hv
  obtain ⟨x0, hx⟩ : ∃ x0, a.x = [x0] := by
    cases e : a.x with
    | nil => rw [e] at hlen; simp at hlen; omega
    | cons x0 xs =>
      cases xs with
      | nil => exact ⟨x0, rfl⟩
      | cons _ _ => rw [e] at hlen; simp at hlen; omega
  obtain ⟨s0, p0, h0⟩ := prologue hv
  obtain ⟨p1, pc1, e1⟩ := early036 h0
  obtain ⟨s2, p2, e2, pc2⟩ := some054 hv e1 pc1 (by omega)
  obtain ⟨s3, p3, h3⟩ := start088 hv e2 pc2 hm x0 (by rw [hx]; rfl)
  obtain ⟨s4, p4, h4⟩ := scan_run hv (a.n - 0) 0 s3 rfl h3
  obtain ⟨t, p5, h5⟩ := found0ba hv h4 hm hx
  exact ⟨t, (((((p0.cat p1).cat p2).cat p3).cat p4).cat p5).mono (by omega), h5⟩

theorem entry_setup {a : Call} (hv : valid layout a = true) (hm : 2 ≤ a.m) :
    ∃ t, Path layout a 4 (entry layout a) t ∧ Setup a t := by
  obtain ⟨s0, p0, h0⟩ := prologue hv
  obtain ⟨p1, pc1, e1⟩ := early036 h0
  obtain ⟨s2, p2, e2, pc2⟩ := some054 hv e1 pc1 (by omega)
  obtain ⟨t, p3, h3⟩ := setup068 hv e2 pc2 hm
  exact ⟨t, ((p0.cat p1).cat p2).cat p3, h3⟩

end NobleByteLev.Myers.Native
