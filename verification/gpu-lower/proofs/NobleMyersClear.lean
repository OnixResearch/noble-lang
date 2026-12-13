import NobleMyersFrame

/-!
0x0ca .. 0x192: word count and top bit, then either the sparse clear (the
table words of every pattern and text byte, for texts shorter than 48 bytes)
or the full clear of all 32·W lines of 64 bytes.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-! ### Arithmetic -/

private theorem m_lt {a : Call} (hv : valid layout a = true) : a.m < 2^30 := by
  obtain ⟨-, -, hmn, hb⟩ := valid_extent hv
  omega

private theorem n_lt {a : Call} (hv : valid layout a = true) : a.n < 2^30 := by
  obtain ⟨-, -, -, hb⟩ := valid_extent hv
  omega

private theorem words_val {m : Nat} (hm : m < 2^30) :
    evalShiftOp .shr (evalAluOp .add (w m) ((0x3f#8).signExtend 64)) 6 = w ((m + 63) / 64) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : m < 2^64 := by omega
  have h2 : m + 63 < 2^64 := by omega
  simp only [evalShiftOp, evalAluOp, w, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show ((0x3f#8).signExtend 64).toNat = 63 from rfl, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2]
  rw [Nat.mod_eq_of_lt (show (m + 63) / 64 < 2^64 by omega)]

private theorem top_val {m : Nat} (hm : m < 2^30) (h1 : 1 ≤ m) :
    evalAluOp .band (evalAluOp .sub (w m) ((0x1#8).signExtend 64)) ((0x3f#8).signExtend 64) =
      w ((m - 1) % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalAluOp, w, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show ((0x3f#8).signExtend 64).toNat = 63 from rfl, show ((0x1#8).signExtend 64).toNat = 1 from rfl,
    show (63 : Nat) = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (show m < 2^64 by omega)]
  rw [show (2^64 - 1 + m) % 2^64 = m - 1 by omega]
  rw [Nat.mod_eq_of_lt (show (m - 1) % 64 < 2^64 by omega)]

private theorem byte_off (b : UInt8) : evalShiftOp .shl (byteW b) 3 = w (8 * b.toNat) := by
  rw [byteW_w, shl_w (by decide) (by have := b.toNat_lt; omega)]
  congr 1
  omega

private theorem line_off {l : Nat} (hl : l < 2^30) : evalShiftOp .shl (w l) 6 = w (64 * l) := by
  rw [shl_w (by decide) (by omega)]
  congr 1
  omega

private theorem mul32 {W : Nat} (hW : W < 2^30) : w W * 0x20#64 = w (32 * W) := by
  apply BitVec.eq_of_toNat_eq
  simp [w, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem disj {i j : Nat} (h : i ≠ j) : 8*i + 8 ≤ 8*j ∨ 8*j + 8 ≤ 8*i := by omega

/-! ### The kept part of the state -/

/-- Everything `Cleared` needs except the PC and the zero table words. -/
private structure Base (a : Call) (s : Cpu) : Prop extends Frame a s where
  two : 2 ≤ a.m
  m : Has s 16 (w a.m)
  yb : Has s 56 a.yptr
  ws : Has s 32 (w (words a))
  top : Has s 64 (w ((a.m - 1) % 64))
  xb : s.r .r10 = a.xptr
  base : s.r .r15 = a.base

private theorem Base.carry {a : Call} {s t : Cpu} (h : Base a s) (ok : t.ok = true)
    (live : t.returned = s.returned) (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp)
    (r10 : t.r .r10 = s.r .r10) (r15 : t.r .r15 = s.r .r15) (stk : t.stack = s.stack)
    (sz : t.scratch.size = s.scratch.size) : Base a t where
  toFrame := h.toFrame.carry ok live sp bp (fun k _ _ => by rw [stk]) sz
  two := h.two
  m := by unfold Has; rw [stk]; exact h.m
  yb := by unfold Has; rw [stk]; exact h.yb
  ws := by unfold Has; rw [stk]; exact h.ws
  top := by unfold Has; rw [stk]; exact h.top
  xb := r10.trans h.xb
  base := r15.trans h.base

private theorem Base.compact {a : Call} {s : Cpu} (h : Base a s) : Base a (compact layout s) where
  toFrame := h.toFrame.compact
  two := h.two
  m := h.m.compact (by decide) (by decide)
  yb := h.yb.compact (by decide) (by decide)
  ws := h.ws.compact (by decide) (by decide)
  top := h.top.compact (by decide) (by decide)
  xb := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.xb
  base := by rw [(compact_preserves layout s 0 (by decide) (by decide)).1]; exact h.base

private theorem Base.with_pc {a : Call} {s : Cpu} (h : Base a s) (pc : Nat) : Base a {s with pc} :=
  h.carry h.ok rfl rfl rfl rfl rfl rfl rfl

private theorem Base.size {a : Call} {s : Cpu} (h : Base a s) : s.scratch.size = 2048 + 40 * a.m :=
  h.toFrame.size

private theorem ws_lt {a : Call} (hv : valid layout a = true) : words a < 2^25 := by
  have := m_lt hv; unfold words; omega

/-! ### 0x0ca -/

private theorem ok0ca {a : Call} {s : Cpu} (h : Setup a s) : (j0ca a s).ok = true := by
  have m64 : s.stack 64 = some (w a.m) := h.m
  have n144 : s.stack 144 = some (w a.n) := h.n
  rw [j0ca_eq]
  simp [s0ca_ok, h.ok, h.inFrame (d := 16) (by decide) (by decide) (by decide),
    h.inFrame (d := 32) (by decide) (by decide) (by decide),
    h.inFrame (d := 64) (by decide) (by decide) (by decide),
    h.inFrame (d := 96) (by decide) (by decide) (by decide), m64, n144]

private theorem base0ca {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Setup a s) :
    Base a (j0ca a s) where
  toFrame := h.toFrame.carry (ok0ca h) (by rw [j0ca_eq, s0ca_returned])
    (by rw [j0ca_eq, s0ca_keep a s .rsp (by decide) (by decide)])
    (by rw [j0ca_eq, s0ca_keep a s .rbp (by decide) (by decide)])
    (fun k _ hk => by rw [j0ca_eq, s0ca_stack_keep a s k (by omega) (by omega)])
    (by rw [j0ca_eq, s0ca_scratch])
  two := h.two
  m := by
    show (j0ca a s).stack 64 = _
    rw [j0ca_eq, s0ca_stack_keep a s 64 (by decide) (by decide)]; exact h.m
  yb := by
    show (j0ca a s).stack 104 = _
    rw [j0ca_eq, s0ca_stack_keep a s 104 (by decide) (by decide)]; exact h.yb
  ws := by
    show (j0ca a s).stack 80 = _
    rw [j0ca_eq, s0ca_slot80, h.m.val, words_val (m_lt hv)]; rfl
  top := by
    show (j0ca a s).stack 112 = _
    rw [j0ca_eq, s0ca_slot112, h.m.val, top_val (m_lt hv) (by have := h.two; omega)]
  xb := by rw [j0ca_eq, s0ca_keep a s .r10 (by decide) (by decide)]; exact h.xb
  base := by rw [j0ca_eq, s0ca_keep a s .r15 (by decide) (by decide)]; exact h.base

private theorem cond0ca {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Setup a s) :
    evalCond .uge (flagsOfSub (s.slot 96) 0x30#64) = decide (48 ≤ a.n) := by
  rw [h.n.val]; exact uge_w (by have := n_lt hv; omega) (by decide)

/-! ### Sparse clear: pattern bytes (0x0f7 .. 0x115) -/

/-- At 0x0fa after `i` pattern bytes. -/
private structure Px (a : Call) (i : Nat) (s : Cpu) : Prop extends Base a s where
  pc : s.pc = 250
  le : i ≤ a.m
  r11 : s.r .r11 = w i
  zero : ∀ b, b ∈ a.x.take i → loadBytes s.scratch (8 * b.toNat) 8 = some 0

/-- At 0x11d after all pattern bytes and `j` text bytes. -/
private structure Py (a : Call) (j : Nat) (s : Cpu) : Prop extends Base a s where
  pc : s.pc = 285
  le : j ≤ a.n
  r11 : s.r .r11 = w j
  zero : ∀ b, (b ∈ a.x ∨ b ∈ a.y.take j) → loadBytes s.scratch (8 * b.toNat) 8 = some 0

private theorem fits_byte (b : UInt8) (m : Nat) : 8 * b.toNat + 8 ≤ 2048 + 40 * m := by
  have := b.toNat_lt; omega

/-- Zeroing the word of `c` keeps every other zero word. -/
private theorem zero_word (buf : Buf) (c : UInt8) (sz : 8 * c.toNat + 8 ≤ buf.size)
    (b : UInt8) (old : b ≠ c → loadBytes buf (8 * b.toNat) 8 = some 0) :
    loadBytes (writeBytes (8 * c.toNat) 0 8 buf) (8 * b.toNat) 8 = some 0 := by
  by_cases e : b = c
  · subst e; exact roundtrip8 _ _ _ sz
  · rw [preserve _ _ _ _ _ _ (disj (fun h => e (UInt8.toNat_inj.mp (by omega))))]
    exact old e

private theorem px_start {a : Call} {s : Cpu} (h : Base a s) (pc : s.pc = 247) :
    Path layout a 1 s (s0f7 a s) ∧ Px a 0 (s0f7 a s) := by
  refine ⟨?_, ⟨h.carry (by rw [s0f7_ok]; exact h.ok) (s0f7_returned a s)
    (s0f7_keep a s .rsp (by decide)) (s0f7_keep a s .rbp (by decide))
    (s0f7_keep a s .r10 (by decide)) (s0f7_keep a s .r15 (by decide)) (s0f7_stack a s)
    (by rw [s0f7_scratch]), rfl, Nat.zero_le _, by rw [s0f7_r11], by simp⟩⟩
  have p := step1 h.toFrame pc (by rw [tick0f7, s0f7_ok]; exact h.ok)
  rwa [tick0f7] at p

private theorem ok0fa {a : Call} {s : Cpu} (h : Base a s) : (j0fa a s).ok = true := by
  have m64 : s.stack 64 = some (w a.m) := h.m
  rw [j0fa_eq]
  simp [s0fa_ok, h.ok, h.inFrame (d := 16) (by decide) (by decide) (by decide), m64]

private theorem base0fa {a : Call} {s : Cpu} (h : Base a s) : Base a (j0fa a s) :=
  h.carry (ok0fa h) (by rw [j0fa_eq, s0fa_returned]) (by rw [j0fa_eq, s0fa_keep a s .rsp (by decide)])
    (by rw [j0fa_eq, s0fa_keep a s .rbp (by decide)]) (by rw [j0fa_eq, s0fa_keep a s .r10 (by decide)])
    (by rw [j0fa_eq, s0fa_keep a s .r15 (by decide)]) (by rw [j0fa_eq, s0fa_stack])
    (by rw [j0fa_eq, s0fa_scratch])

private theorem px_end {a : Call} {i : Nat} {s : Cpu} (hv : valid layout a = true) (h : Px a i s)
    (done : a.m ≤ i) : ∃ t, Path layout a 1 s t ∧ Base a t ∧ t.pc = 282 ∧
      ∀ b, b ∈ a.x → loadBytes t.scratch (8 * b.toNat) 8 = some 0 := by
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 16)) = true := by
    rw [h.r11, h.m.val, uge_w (by have := m_lt hv; have := h.le; omega)
      (by have := m_lt hv; omega)]; simp [done]
  have t := tick0fa_taken a s cond
  have p := step1 h.toFrame h.pc (by rw [t]; exact ok0fa h.toBase)
  rw [t] at p
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  refine ⟨_, p, (base0fa h.toBase).with_pc 282, rfl, fun b mem => ?_⟩
  show loadBytes (j0fa a s).scratch _ 8 = _
  rw [j0fa_eq, s0fa_scratch]
  exact h.zero b (by rw [List.take_of_length_le (by omega)]; exact mem)

/-- 0x103: zero the table word of a pattern byte. -/
private theorem clr103 {a : Call} {s : Cpu} {c : UInt8} (hv : valid layout a = true) (h : Base a s)
    (pc : s.pc = 259) (load : loadHeap a s (s.r .r10 + s.r .r11) true = some (byteW c)) :
    ∃ t, Path layout a 1 s t ∧ Base a t ∧ t.pc = 277 ∧ t.r .r11 = s.r .r11 ∧
      t.scratch = writeBytes (8 * c.toNat) 0 8 s.scratch := by
  have ok : (s103 a s).ok = true := by simp [s103_ok, h.ok, load]
  have addr : effective (s103 a s) ⟨.r15, some .r9, 0x0#64⟩ = a.base + w (8 * c.toNat) := by
    show (s103 a s).r .r15 + (s103 a s).r .r9 = _
    rw [s103_keep a s .r15 (by decide) (by decide) (by decide), h.base, s103_r9, load,
      Option.getD_some, byte_off]
  have st := store_scratch (r := .rax) hv (by decide) addr (by rw [s103_scratch]; exact h.size)
    (fits_byte c a.m)
  have t : tick layout a 259 s =
      {s103 a s with scratch := writeBytes (8 * c.toNat) ((s103 a s).r .rax) 8 (s103 a s).scratch} := by
    rw [tick103, st, shrink_fwd]; show 259 < (s103 a s).pc; rw [s103_pc]; decide
  have p := step1 h.toFrame pc (by rw [t]; exact ok)
  rw [t] at p
  dsimp only at p
  refine ⟨_, p, h.carry ok (s103_returned a s) (s103_keep a s .rsp (by decide) (by decide) (by decide))
    (s103_keep a s .rbp (by decide) (by decide) (by decide))
    (s103_keep a s .r10 (by decide) (by decide) (by decide))
    (s103_keep a s .r15 (by decide) (by decide) (by decide)) (s103_stack a s)
    (by simp only [writeBytes_size, s103_scratch]), s103_pc a s,
    s103_keep a s .r11 (by decide) (by decide) (by decide), ?_⟩
  rw [s103_rax, s103_scratch, show (0#64 : W) = 0 from rfl]

/-- 0x126: zero the table word of a text byte. -/
private theorem clr126 {a : Call} {s : Cpu} {c : UInt8} (hv : valid layout a = true) (h : Base a s)
    (pc : s.pc = 294) (load : loadHeap a s (s.slot 56 + s.r .r11) true = some (byteW c)) :
    ∃ t, Path layout a 1 s t ∧ Base a t ∧ t.pc = 316 ∧ t.r .r11 = s.r .r11 ∧
      t.scratch = writeBytes (8 * c.toNat) 0 8 s.scratch := by
  have y104 : s.stack 104 = some a.yptr := h.yb
  have ok : (s126 a s).ok = true := by
    simp [s126_ok, h.ok, h.inFrame (d := 56) (by decide) (by decide) (by decide), y104, load]
  have addr : effective (s126 a s) ⟨.r15, some .r9, 0x0#64⟩ = a.base + w (8 * c.toNat) := by
    show (s126 a s).r .r15 + (s126 a s).r .r9 = _
    rw [s126_keep a s .r15 (by decide) (by decide) (by decide) (by decide), h.base, s126_r9, load,
      Option.getD_some, byte_off]
  have st := store_scratch (r := .rax) hv (by decide) addr (by rw [s126_scratch]; exact h.size)
    (fits_byte c a.m)
  have t : tick layout a 294 s =
      {s126 a s with scratch := writeBytes (8 * c.toNat) ((s126 a s).r .rax) 8 (s126 a s).scratch} := by
    rw [tick126, st, shrink_fwd]; show 294 < (s126 a s).pc; rw [s126_pc]; decide
  have p := step1 h.toFrame pc (by rw [t]; exact ok)
  rw [t] at p
  dsimp only at p
  refine ⟨_, p, h.carry ok (s126_returned a s) (s126_keep a s .rsp (by decide) (by decide) (by decide) (by decide))
    (s126_keep a s .rbp (by decide) (by decide) (by decide) (by decide))
    (s126_keep a s .r10 (by decide) (by decide) (by decide) (by decide))
    (s126_keep a s .r15 (by decide) (by decide) (by decide) (by decide)) (s126_stack a s)
    (by simp only [writeBytes_size, s126_scratch]), s126_pc a s,
    s126_keep a s .r11 (by decide) (by decide) (by decide) (by decide), ?_⟩
  rw [s126_rax, s126_scratch, show (0#64 : W) = 0 from rfl]

private theorem px_step {a : Call} {i : Nat} {s : Cpu} (hv : valid layout a = true) (h : Px a i s)
    (lt : i < a.m) : ∃ t, Path layout a 3 s t ∧ Px a (i+1) t := by
  obtain ⟨hx, -, -, -⟩ := valid_extent hv
  obtain ⟨c, hc⟩ : ∃ c, a.x[i]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 16)) = false := by
    rw [h.r11, h.m.val, uge_w (by have := m_lt hv; omega) (by have := m_lt hv; omega)]
    simp; omega
  have t1 := tick0fa_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok0fa h.toBase)
  rw [t1] at p1
  have b1 := base0fa h.toBase
  have r11 : (j0fa a s).r .r11 = w i := by rw [j0fa_eq, s0fa_keep a s .r11 (by decide)]; exact h.r11
  have load : loadHeap a (j0fa a s) ((j0fa a s).r .r10 + (j0fa a s).r .r11) true = some (byteW c) := by
    rw [b1.xb, r11]; exact readX hv _ hc
  obtain ⟨s2, p2, b2, pc2, r11', scr⟩ := clr103 hv b1 (by rw [j0fa_eq, s0fa_pc]) load
  have t3 := tick115 a s2
  have p3 := step1 b2.toFrame pc2 (by rw [t3, compact_ok, s115_ok]; exact b2.ok)
  rw [t3] at p3
  have b3 : Base a (s115 a s2) := b2.carry (by rw [s115_ok]; exact b2.ok) (s115_returned a s2)
    (s115_keep a s2 .rsp (by decide)) (s115_keep a s2 .rbp (by decide))
    (s115_keep a s2 .r10 (by decide)) (s115_keep a s2 .r15 (by decide)) (s115_stack a s2)
    (by rw [s115_scratch])
  refine ⟨_, (p1.cat p2).cat p3, ⟨(b3.with_pc 250).compact, rfl, by omega, ?_, ?_⟩⟩
  · rw [(compact_preserves layout _ 0 (by decide) (by decide)).1]
    show (s115 a s2).r .r11 = _
    rw [s115_r11, r11', r11, w_succ]
  · intro b mem
    show loadBytes (s115 a s2).scratch _ 8 = _
    rw [s115_scratch, scr, j0fa_eq, s0fa_scratch]
    apply zero_word _ _ (by rw [h.size]; exact fits_byte c a.m)
    intro ne
    rw [List.take_add_one, List.mem_append] at mem
    rcases mem with old | last
    · exact h.zero b old
    · rw [hc] at last; simp at last; exact absurd last ne

private theorem px_run {a : Call} (hv : valid layout a = true) :
    ∀ (r i : Nat) (s : Cpu), a.m - i = r → Px a i s →
      ∃ t, Path layout a (3 * r + 1) s t ∧ Base a t ∧ t.pc = 282 ∧
        ∀ b, b ∈ a.x → loadBytes t.scratch (8 * b.toNat) 8 = some 0
  | 0, i, s, hr, h => by
    obtain ⟨t, p, rest⟩ := px_end hv h (by omega)
    exact ⟨t, p.mono (by omega), rest⟩
  | r+1, i, s, hr, h => by
    obtain ⟨t, p, h'⟩ := px_step hv h (by omega)
    obtain ⟨u, q, rest⟩ := px_run hv r (i+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), rest⟩

/-! ### Sparse clear: text bytes (0x11a .. 0x13c) -/

private theorem py_start {a : Call} {s : Cpu} (h : Base a s) (pc : s.pc = 282)
    (zx : ∀ b, b ∈ a.x → loadBytes s.scratch (8 * b.toNat) 8 = some 0) :
    ∃ t, Path layout a 1 s t ∧ Py a 0 t := by
  have p := step1 h.toFrame pc (by rw [tick11a, s11a_ok]; exact h.ok)
  rw [tick11a] at p
  refine ⟨_, p, ⟨h.carry (by rw [s11a_ok]; exact h.ok) (s11a_returned a s)
    (s11a_keep a s .rsp (by decide)) (s11a_keep a s .rbp (by decide))
    (s11a_keep a s .r10 (by decide)) (s11a_keep a s .r15 (by decide)) (s11a_stack a s)
    (by rw [s11a_scratch]), rfl, Nat.zero_le _, by rw [s11a_r11], ?_⟩⟩
  intro b hb
  rw [s11a_scratch]
  rcases hb with hb | hb
  · exact zx b hb
  · simp at hb

private theorem ok11d {a : Call} {s : Cpu} (h : Base a s) : (j11d a s).ok = true := by
  have n144 : s.stack 144 = some (w a.n) := h.n
  rw [j11d_eq]
  simp [s11d_ok, h.ok, h.inFrame (d := 96) (by decide) (by decide) (by decide), n144]

private theorem base11d {a : Call} {s : Cpu} (h : Base a s) : Base a (j11d a s) :=
  h.carry (ok11d h) (by rw [j11d_eq, s11d_returned]) (by rw [j11d_eq, s11d_keep a s .rsp (by decide)])
    (by rw [j11d_eq, s11d_keep a s .rbp (by decide)]) (by rw [j11d_eq, s11d_keep a s .r10 (by decide)])
    (by rw [j11d_eq, s11d_keep a s .r15 (by decide)]) (by rw [j11d_eq, s11d_stack])
    (by rw [j11d_eq, s11d_scratch])

private theorem py_step {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Py a j s)
    (lt : j < a.n) : ∃ t, Path layout a 3 s t ∧ Py a (j+1) t := by
  obtain ⟨-, hy, -, -⟩ := valid_extent hv
  obtain ⟨c, hc⟩ : ∃ c, a.y[j]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 96)) = false := by
    rw [h.r11, h.n.val, uge_w (by have := n_lt hv; omega) (by have := n_lt hv; omega)]
    simp; omega
  have t1 := tick11d_fall a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok11d h.toBase)
  rw [t1] at p1
  have b1 := base11d h.toBase
  have r11 : (j11d a s).r .r11 = w j := by rw [j11d_eq, s11d_keep a s .r11 (by decide)]; exact h.r11
  have load : loadHeap a (j11d a s) ((j11d a s).slot 56 + (j11d a s).r .r11) true = some (byteW c) := by
    rw [b1.yb.val, r11]; exact readY hv _ hc
  obtain ⟨s2, p2, b2, pc2, r11', scr⟩ := clr126 hv b1 (by rw [j11d_eq, s11d_pc]) load
  have t3 := tick13c a s2
  have p3 := step1 b2.toFrame pc2 (by rw [t3, compact_ok, s13c_ok]; exact b2.ok)
  rw [t3] at p3
  have b3 : Base a (s13c a s2) := b2.carry (by rw [s13c_ok]; exact b2.ok) (s13c_returned a s2)
    (s13c_keep a s2 .rsp (by decide)) (s13c_keep a s2 .rbp (by decide))
    (s13c_keep a s2 .r10 (by decide)) (s13c_keep a s2 .r15 (by decide)) (s13c_stack a s2)
    (by rw [s13c_scratch])
  refine ⟨_, (p1.cat p2).cat p3, ⟨(b3.with_pc 285).compact, rfl, by omega, ?_, ?_⟩⟩
  · rw [(compact_preserves layout _ 0 (by decide) (by decide)).1]
    show (s13c a s2).r .r11 = _
    rw [s13c_r11, r11', r11, w_succ]
  · intro b mem
    show loadBytes (s13c a s2).scratch _ 8 = _
    rw [s13c_scratch, scr, j11d_eq, s11d_scratch]
    apply zero_word _ _ (by rw [h.size]; exact fits_byte c a.m)
    intro ne
    rcases mem with inx | iny
    · exact h.zero b (.inl inx)
    · rw [List.take_add_one, List.mem_append] at iny
      rcases iny with old | last
      · exact h.zero b (.inr old)
      · rw [hc] at last; simp at last; exact absurd last ne

private theorem cleared_of {a : Call} {s : Cpu} (h : Base a s)
    (zero : ∀ (b : UInt8) (k : Nat), k < words a → (48 ≤ a.n ∨ b ∈ a.x ∨ b ∈ a.y) →
      loadBytes s.scratch (8 * (b.toNat * words a + k)) 8 = some 0) :
    Cleared a {s with pc := 402} :=
  ⟨with_pc h.toFrame 402, rfl, h.two, h.m, h.yb, h.ws, h.top, h.xb, h.base, zero⟩

private theorem py_end {a : Call} {j : Nat} {s : Cpu} (hv : valid layout a = true) (h : Py a j s)
    (done : a.n ≤ j) (small : a.n < 48) : ∃ t, Path layout a 2 s t ∧ Cleared a t := by
  obtain ⟨-, hy, hmn, -⟩ := valid_extent hv
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.slot 96)) = true := by
    rw [h.r11, h.n.val, uge_w (by have := n_lt hv; have := h.le; omega) (by have := n_lt hv; omega)]
    simp [done]
  have t1 := tick11d_taken a s cond
  have p1 := step1 h.toFrame h.pc (by rw [t1]; exact ok11d h.toBase)
  rw [t1] at p1
  have b1 := (base11d h.toBase).with_pc 321
  have p2 := step1 b1.toFrame rfl (by rw [tick141, s141_ok]; exact b1.ok)
  rw [tick141] at p2
  have b2 : Base a (s141 a {j11d a s with pc := 321}) := b1.carry (by rw [s141_ok]; exact b1.ok)
    (s141_returned a _) (by rw [s141_regs]) (by rw [s141_regs]) (by rw [s141_regs]) (by rw [s141_regs])
    (s141_stack a _) (by rw [s141_scratch])
  refine ⟨_, p1.cat p2, cleared_of b2 ?_⟩
  have w1 : words a = 1 := by have := h.two; unfold words; omega
  intro b k hk which
  rw [w1] at hk ⊢
  have k0 : k = 0 := by omega
  subst k0
  rw [s141_scratch, show 8 * (b.toNat * 1 + 0) = 8 * b.toNat by omega]
  show loadBytes (j11d a s).scratch _ 8 = _
  rw [j11d_eq, s11d_scratch]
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

/-! ### Full clear: 32·W lines of 64 bytes (0x143 .. 0x18d) -/

/-- At 0x14e after \`l\` cleared lines. -/
private structure Ln (a : Call) (l : Nat) (s : Cpu) : Prop extends Base a s where
  pc : s.pc = 334
  le : l ≤ 32 * words a
  r11 : s.r .r11 = w l
  rdi : s.r .rdi = w (32 * words a)
  zero : ∀ q, q < 8 * l → loadBytes s.scratch (8 * q) 8 = some 0

private theorem full143 {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Base a s)
    (pc : s.pc = 323) : ∃ t, Path layout a 1 s t ∧ Ln a 0 t := by
  have w80 : s.stack 80 = some (w (words a)) := h.ws
  have ok : (s143 a s).ok = true := by
    simp [s143_ok, h.ok, h.inFrame (d := 32) (by decide) (by decide) (by decide), w80]
  have p := step1 h.toFrame pc (by rw [tick143]; exact ok)
  rw [tick143] at p
  refine ⟨_, p, ⟨h.carry ok (s143_returned a s) (s143_keep a s .rsp (by decide) (by decide) (by decide))
    (s143_keep a s .rbp (by decide) (by decide) (by decide))
    (s143_keep a s .r10 (by decide) (by decide) (by decide))
    (s143_keep a s .r15 (by decide) (by decide) (by decide)) (s143_stack a s)
    (by rw [s143_scratch]), s143_pc a s, Nat.zero_le _, by rw [s143_r11], ?_, by simp⟩⟩
  rw [s143_rdi, h.ws.val, mul32 (by have := ws_lt hv; omega)]

private theorem zero_after (buf : Buf) (o q : Nat) (ho : o % 8 = 0) (sz : o + 8 ≤ buf.size)
    (old : 8 * q ≠ o → loadBytes buf (8 * q) 8 = some 0) :
    loadBytes (writeBytes o 0 8 buf) (8 * q) 8 = some 0 := by
  by_cases e : 8 * q = o
  · subst e; exact roundtrip8 _ _ _ sz
  · rw [preserve _ _ _ _ _ _ (by omega)]
    exact old e

private theorem line_zero (buf : Buf) (l : Nat) (sz : 64 * l + 64 ≤ buf.size)
    (old : ∀ q, q < 8 * l → loadBytes buf (8 * q) 8 = some 0) (q : Nat) (hq : q < 8 * (l + 1)) :
    loadBytes (writeBytes (64*l+56) 0 8 (writeBytes (64*l+48) 0 8 (writeBytes (64*l+40) 0 8
      (writeBytes (64*l+32) 0 8 (writeBytes (64*l+24) 0 8 (writeBytes (64*l+16) 0 8
      (writeBytes (64*l+8) 0 8 (writeBytes (64*l) 0 8 buf)))))))) (8 * q) 8 = some 0 := by
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by simp only [writeBytes_size]; omega); intro _
  apply zero_after _ _ _ (by omega) (by omega); intro _
  exact old q (by omega)

/-- One of the seven stores of zero at \`r8 + D\` (0x163 .. 0x187). -/
private theorem zst {a : Call} {s : Cpu} {PC NX off : Nat} {D : W} (f : Call → Cpu → Cpu)
    (hv : valid layout a = true) (h : Base a s) (pc : s.pc = PC)
    (tk : tick layout a PC s =
      shrink layout (step layout a (f a s) (Inst.store false ⟨.r8, none, D⟩ .rax)) PC)
    (fpc : (f a s).pc = NX) (lt : PC < NX) (fok : (f a s).ok = s.ok)
    (fret : (f a s).returned = s.returned) (fr : (f a s).r = updateReg s.r .rax 0#64)
    (fstk : (f a s).stack = s.stack) (fscr : (f a s).scratch = s.scratch)
    (addr : s.r .r8 + D = a.base + w off) (hD : (D == 0) = false) (fits : off + 8 ≤ 2048 + 40 * a.m) :
    ∃ t, Path layout a 1 s t ∧ Base a t ∧ t.pc = NX ∧ t.r .r8 = s.r .r8 ∧ t.r .r11 = s.r .r11 ∧
      t.r .rdi = s.r .rdi ∧ t.scratch = writeBytes off 0 8 s.scratch := by
  have keep : ∀ r, r ≠ .rax → (f a s).r r = s.r r := fun r hr => by rw [fr, updateReg_ne _ _ hr]
  have eff : effective (f a s) ⟨.r8, none, D⟩ = a.base + w off := by
    simp only [effective, hD, keep .r8 (by decide)]
    exact addr
  have st := store_scratch (r := .rax) hv (show Gpr.r8 ≠ Gpr.rbp by decide) eff
    (by rw [fscr]; exact h.size) fits
  have t : tick layout a PC s = {f a s with scratch := writeBytes off ((f a s).r .rax) 8 (f a s).scratch} := by
    rw [tk, st, shrink_fwd]; show PC < (f a s).pc; rw [fpc]; exact lt
  have ok : (f a s).ok = true := by rw [fok]; exact h.ok
  have p := step1 h.toFrame pc (by rw [t]; exact ok)
  rw [t] at p
  dsimp only at p
  refine ⟨_, p, h.carry ok fret (keep .rsp (by decide)) (keep .rbp (by decide)) (keep .r10 (by decide))
    (keep .r15 (by decide)) fstk (by simp only [writeBytes_size, fscr]), fpc, keep .r8 (by decide),
    keep .r11 (by decide), keep .rdi (by decide), ?_⟩
  rw [fr, updateReg_eq, fscr, show (0#64 : W) = 0 from rfl]

private theorem ok14e {a : Call} {s : Cpu} (h : Base a s) : (j14e a s).ok = true := by
  rw [j14e_eq, s14e_ok, h.ok]; rfl

private theorem base14e {a : Call} {s : Cpu} (h : Base a s) : Base a (j14e a s) :=
  h.carry (ok14e h) (by rw [j14e_eq, s14e_returned]) (by rw [j14e_eq, s14e_regs])
    (by rw [j14e_eq, s14e_regs]) (by rw [j14e_eq, s14e_regs]) (by rw [j14e_eq, s14e_regs])
    (by rw [j14e_eq, s14e_stack]) (by rw [j14e_eq, s14e_scratch])

private theorem line_end {a : Call} {l : Nat} {s : Cpu} (hv : valid layout a = true) (h : Ln a l s)
    (done : 32 * words a ≤ l) : ∃ t, Path layout a 1 s t ∧ Cleared a t := by
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.r .rdi)) = true := by
    have := ws_lt hv
    rw [h.r11, h.rdi, uge_w (by have := h.le; omega) (by omega)]; simp [done]
  have t := tick14e_taken a s cond
  have p := step1 h.toFrame h.pc (by rw [t]; exact ok14e h.toBase)
  rw [t] at p
  refine ⟨_, p, cleared_of (base14e h.toBase) ?_⟩
  intro b k hk _
  rw [j14e_eq, s14e_scratch]
  apply h.zero
  have := b.toNat_lt
  have : b.toNat * words a + k < 256 * words a := by
    have := Nat.mul_le_mul_right (words a) (show b.toNat + 1 ≤ 256 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  omega

private theorem addr_off (x : W) (o k : Nat) : x + w o + BitVec.ofNat 64 k = x + w (o + k) := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 k = w k from rfl, w_add]

/-- 0x153: point r8 at line \`l\` and zero its first qword. -/
private theorem st153 {a : Call} {s : Cpu} {l : Nat} (hv : valid layout a = true) (h : Base a s)
    (pc : s.pc = 339) (r11 : s.r .r11 = w l) (hl : l < 2^30) (fits : 64 * l + 8 ≤ 2048 + 40 * a.m) :
    ∃ t, Path layout a 1 s t ∧ Base a t ∧ t.pc = 355 ∧ t.r .r8 = a.base + w (64 * l) ∧
      t.r .r11 = s.r .r11 ∧ t.r .rdi = s.r .rdi ∧ t.scratch = writeBytes (64 * l) 0 8 s.scratch := by
  have r8 : (s153 a s).r .r8 = a.base + w (64 * l) := by
    rw [s153_r8, h.base, r11, line_off hl]
  have eff : effective (s153 a s) ⟨.r8, none, 0x0#64⟩ = a.base + w (64 * l) := by
    show (s153 a s).r .r8 = _
    exact r8
  have st := store_scratch (r := .rax) hv (show Gpr.r8 ≠ Gpr.rbp by decide) eff
    (by rw [s153_scratch]; exact h.size) fits
  have t : tick layout a 339 s =
      {s153 a s with scratch := writeBytes (64 * l) ((s153 a s).r .rax) 8 (s153 a s).scratch} := by
    rw [tick153, st, shrink_fwd]; show 339 < (s153 a s).pc; rw [s153_pc]; decide
  have ok : (s153 a s).ok = true := by rw [s153_ok]; exact h.ok
  have p := step1 h.toFrame pc (by rw [t]; exact ok)
  rw [t] at p
  dsimp only at p
  refine ⟨_, p, h.carry ok (s153_returned a s)
    (s153_keep a s .rsp (by decide) (by decide) (by decide))
    (s153_keep a s .rbp (by decide) (by decide) (by decide))
    (s153_keep a s .r10 (by decide) (by decide) (by decide))
    (s153_keep a s .r15 (by decide) (by decide) (by decide)) (s153_stack a s)
    (by simp only [writeBytes_size, s153_scratch]), s153_pc a s, r8,
    s153_keep a s .r11 (by decide) (by decide) (by decide),
    s153_keep a s .rdi (by decide) (by decide) (by decide), ?_⟩
  rw [s153_rax, s153_scratch, show (0#64 : W) = 0 from rfl]

private theorem line_step {a : Call} {l : Nat} {s : Cpu} (hv : valid layout a = true) (h : Ln a l s)
    (lt : l < 32 * words a) : ∃ t, Path layout a 10 s t ∧ Ln a (l+1) t := by
  have hW := ws_lt hv
  have room : 64 * l + 64 ≤ 2048 + 40 * a.m := by
    have := h.two
    have hw : words a = (a.m + 63) / 64 := rfl
    omega
  have cond : evalCond .uge (flagsOfSub (s.r .r11) (s.r .rdi)) = false := by
    rw [h.r11, h.rdi, uge_w (by omega) (by omega)]; simp; omega
  have t0 := tick14e_fall a s cond
  have p0 := step1 h.toFrame h.pc (by rw [t0]; exact ok14e h.toBase)
  rw [t0] at p0
  have b0 := base14e h.toBase
  have r11₀ : (j14e a s).r .r11 = w l := by rw [j14e_eq, s14e_regs]; exact h.r11
  have rdi₀ : (j14e a s).r .rdi = w (32 * words a) := by rw [j14e_eq, s14e_regs]; exact h.rdi
  have scr₀ : (j14e a s).scratch = s.scratch := by rw [j14e_eq, s14e_scratch]
  obtain ⟨s1, p1, b1, pc1, r8₁, r11₁, rdi₁, scr₁⟩ :=
    st153 hv b0 (by rw [j14e_eq, s14e_pc]) r11₀ (by omega) (by omega)
  obtain ⟨s2, p2, b2, pc2, r8₂, r11₂, rdi₂, scr₂⟩ := zst (off := 64 * l + 8) s163 hv b1 pc1
    (tick163 a s1) (s163_pc a s1) (by decide) (s163_ok a s1) (s163_returned a s1) (s163_regs a s1)
    (s163_stack a s1) (s163_scratch a s1) (by rw [r8₁, addr_off]) (by decide) (by omega)
  obtain ⟨s3, p3, b3, pc3, r8₃, r11₃, rdi₃, scr₃⟩ := zst (off := 64 * l + 16) s169 hv b2 pc2
    (tick169 a s2) (s169_pc a s2) (by decide) (s169_ok a s2) (s169_returned a s2) (s169_regs a s2)
    (s169_stack a s2) (s169_scratch a s2) (by rw [r8₂, r8₁, addr_off]) (by decide) (by omega)
  obtain ⟨s4, p4, b4, pc4, r8₄, r11₄, rdi₄, scr₄⟩ := zst (off := 64 * l + 24) s16f hv b3 pc3
    (tick16f a s3) (s16f_pc a s3) (by decide) (s16f_ok a s3) (s16f_returned a s3) (s16f_regs a s3)
    (s16f_stack a s3) (s16f_scratch a s3) (by rw [r8₃, r8₂, r8₁, addr_off]) (by decide) (by omega)
  obtain ⟨s5, p5, b5, pc5, r8₅, r11₅, rdi₅, scr₅⟩ := zst (off := 64 * l + 32) s175 hv b4 pc4
    (tick175 a s4) (s175_pc a s4) (by decide) (s175_ok a s4) (s175_returned a s4) (s175_regs a s4)
    (s175_stack a s4) (s175_scratch a s4) (by rw [r8₄, r8₃, r8₂, r8₁, addr_off]) (by decide)
    (by omega)
  obtain ⟨s6, p6, b6, pc6, r8₆, r11₆, rdi₆, scr₆⟩ := zst (off := 64 * l + 40) s17b hv b5 pc5
    (tick17b a s5) (s17b_pc a s5) (by decide) (s17b_ok a s5) (s17b_returned a s5) (s17b_regs a s5)
    (s17b_stack a s5) (s17b_scratch a s5) (by rw [r8₅, r8₄, r8₃, r8₂, r8₁, addr_off]) (by decide)
    (by omega)
  obtain ⟨s7, p7, b7, pc7, r8₇, r11₇, rdi₇, scr₇⟩ := zst (off := 64 * l + 48) s181 hv b6 pc6
    (tick181 a s6) (s181_pc a s6) (by decide) (s181_ok a s6) (s181_returned a s6) (s181_regs a s6)
    (s181_stack a s6) (s181_scratch a s6) (by rw [r8₆, r8₅, r8₄, r8₃, r8₂, r8₁, addr_off])
    (by decide) (by omega)
  obtain ⟨s8, p8, b8, pc8, -, r11₈, rdi₈, scr₈⟩ := zst (off := 64 * l + 56) s187 hv b7 pc7
    (tick187 a s7) (s187_pc a s7) (by decide) (s187_ok a s7) (s187_returned a s7) (s187_regs a s7)
    (s187_stack a s7) (s187_scratch a s7) (by rw [r8₇, r8₆, r8₅, r8₄, r8₃, r8₂, r8₁, addr_off])
    (by decide) (by omega)
  have t9 := tick18d a s8
  have ok9 : (s18d a s8).ok = true := by rw [s18d_ok]; exact b8.ok
  have p9 := step1 b8.toFrame pc8 (by rw [t9, compact_ok]; exact ok9)
  rw [t9] at p9
  have b9 : Base a (s18d a s8) := b8.carry ok9 (s18d_returned a s8) (s18d_keep a s8 .rsp (by decide))
    (s18d_keep a s8 .rbp (by decide)) (s18d_keep a s8 .r10 (by decide))
    (s18d_keep a s8 .r15 (by decide)) (s18d_stack a s8) (by rw [s18d_scratch])
  have rr := (compact_preserves layout {s18d a s8 with pc := 334} 0 (by decide) (by decide)).1
  refine ⟨_, ((((((((p0.cat p1).cat p2).cat p3).cat p4).cat p5).cat p6).cat p7).cat p8).cat p9,
    ⟨(b9.with_pc 334).compact, rfl, by omega, ?_, ?_, ?_⟩⟩
  · rw [rr]
    show (s18d a s8).r .r11 = _
    rw [s18d_r11, r11₈, r11₇, r11₆, r11₅, r11₄, r11₃, r11₂, r11₁, r11₀, w_succ]
  · rw [rr]
    show (s18d a s8).r .rdi = _
    rw [s18d_keep a s8 .rdi (by decide), rdi₈, rdi₇, rdi₆, rdi₅, rdi₄, rdi₃, rdi₂, rdi₁, rdi₀]
  · intro q hq
    show loadBytes (s18d a s8).scratch _ 8 = _
    rw [s18d_scratch, scr₈, scr₇, scr₆, scr₅, scr₄, scr₃, scr₂, scr₁, scr₀]
    exact line_zero _ l (by rw [h.size]; exact room) h.zero q hq

private theorem line_run {a : Call} (hv : valid layout a = true) :
    ∀ (r l : Nat) (s : Cpu), 32 * words a - l = r → Ln a l s →
      ∃ t, Path layout a (10 * r + 1) s t ∧ Cleared a t
  | 0, l, s, hr, h => by
    obtain ⟨t, p, c⟩ := line_end hv h (by omega)
    exact ⟨t, p.mono (by omega), c⟩
  | r+1, l, s, hr, h => by
    obtain ⟨t, p, h'⟩ := line_step hv h (by omega)
    obtain ⟨u, q, c⟩ := line_run hv r (l+1) t (by omega) h'
    exact ⟨u, (p.cat q).mono (by omega), c⟩

/-! ### The region -/

theorem clear_run {a : Call} {s : Cpu} (hv : valid layout a = true) (h : Setup a s) :
    ∃ t, Path layout a (4 * (a.m + a.n) + 320 * words a + 16) s t ∧ Cleared a t := by
  have b := base0ca hv h
  by_cases small : a.n < 48
  · have t := tick0ca_fall a s (by rw [cond0ca hv h]; simp; omega)
    have p := step1 h.toFrame h.pc (by rw [t]; exact (ok0ca h))
    rw [t] at p
    obtain ⟨p1, h1⟩ := px_start b (by rw [j0ca_eq, s0ca_pc])
    obtain ⟨s2, p2, b2, pc2, zx⟩ := px_run hv (a.m - 0) 0 _ rfl h1
    obtain ⟨s3, p3, h3⟩ := py_start b2 pc2 zx
    obtain ⟨t4, p4, c4⟩ := py_run hv small (a.n - 0) 0 s3 rfl h3
    exact ⟨t4, ((((p.cat p1).cat p2).cat p3).cat p4).mono (by omega), c4⟩
  · have t := tick0ca_taken a s (by rw [cond0ca hv h]; simp; omega)
    have p := step1 h.toFrame h.pc (by rw [t]; exact (ok0ca h))
    rw [t] at p
    obtain ⟨s1, p1, h1⟩ := full143 hv (b.with_pc 323) rfl
    obtain ⟨t2, p2, c2⟩ := line_run hv (32 * words a - 0) 0 s1 rfl h1
    exact ⟨t2, ((p.cat p1).cat p2).mono (by omega), c2⟩

end NobleByteLev.Myers.Native
