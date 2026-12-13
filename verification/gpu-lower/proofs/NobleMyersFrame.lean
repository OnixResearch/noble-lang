import NobleNativeMemory
import NobleMyersSteps
import NobleByteLevenshtein

/-!
Shared contracts for the native proof of `kernels/search/levenshtein.nssa`
(superopt build). `NobleMyersSteps` is generated from the exact image; this
module fixes the states at the cut points between proof regions:

* `Setup`   at 0x0ca: two or more pattern bytes, pointers and lengths in place;
* `Cleared` at 0x192: the equality table slots that are later read are zero;
* `Multi`   at 0x34d: two or more words, masks and initial planes in scratch;
* `Done`    at 0x762: the score slot holds the edit distance;
* `Exiting` at 0x76a: the return slot holds the result.

`Frame` is kept by every fragment between the prologue and the epilogue.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

@[simp] theorem layout_locals : layout.locals = 112 := rfl
@[simp] theorem layout_frame : layout.frame = 160 := rfl
@[simp] theorem layout_space (m : Nat) : layout.space m = 2048 + 40 * m := rfl

/-- The stack qword at `rbp - d`. -/
def Has (s : Cpu) (d : Nat) (v : W) : Prop := s.stack (48+d) = some v

theorem Has.val {s : Cpu} {d : Nat} {v : W} (h : Has s d v) : s.slot d = v := by
  unfold Cpu.slot
  simp [show s.stack (48+d) = some v from h]

theorem Has.isSome {s : Cpu} {d : Nat} {v : W} (h : Has s d v) :
    (s.stack (48+d)).isSome = true := by
  simp [show s.stack (48+d) = some v from h]

theorem Has.compact {s : Cpu} {d : Nat} {v : W} (h : Has s d v) (al : d % 8 = 0) (hi : d ≤ 112) :
    Has (compact layout s) d v := by
  unfold Has
  rw [(compact_preserves layout s (48+d) (by omega) (by simp; omega)).2]
  exact h

/-- Pattern words of 64 bytes, rounded up. -/
def words (a : Call) : Nat := (a.m + 63) / 64

/-- Kept by every fragment between the prologue and the epilogue. -/
structure Frame (a : Call) (s : Cpu) : Prop where
  ok : s.ok = true
  live : s.returned = none
  sp : s.r .rsp = a.sp - w 160
  bp : s.r .rbp = a.sp - 48
  bx : s.stack 8 = some (a.regs .rbx)
  r12 : s.stack 16 = some (a.regs .r12)
  r13 : s.stack 24 = some (a.regs .r13)
  r14 : s.stack 32 = some (a.regs .r14)
  r15 : s.stack 40 = some (a.regs .r15)
  rbp : s.stack 48 = some (a.regs .rbp)
  size : s.scratch.size = 2048 + 40 * a.m
  n : Has s 96 (w a.n)

theorem Frame.inFrame {a : Call} {s : Cpu} (h : Frame a s) {d : Nat}
    (lo : 8 ≤ d) (hi : d ≤ 112) (al : d % 8 = 0) : inFrame layout a s d = true := by
  unfold NobleByteLev.Native.inFrame
  rw [layout_frame, layout_locals, h.sp, h.bp]
  simp [lo, hi, al]

/-- A fragment that writes no register `rsp`/`rbp`, no pushed slot, not the
length slot, and keeps the scratch size, keeps the frame. Only aligned keys
matter: compaction rebuilds the stack map from them. -/
theorem Frame.carry {a : Call} {s t : Cpu} (h : Frame a s) (ok : t.ok = true)
    (live : t.returned = s.returned) (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp)
    (stk : ∀ k, k % 8 = 0 → (k ≤ 48 ∨ k = 144) → t.stack k = s.stack k)
    (sz : t.scratch.size = s.scratch.size) : Frame a t where
  ok := ok
  live := live.trans h.live
  sp := sp.trans h.sp
  bp := bp.trans h.bp
  bx := (stk 8 rfl (.inl (by decide))).trans h.bx
  r12 := (stk 16 rfl (.inl (by decide))).trans h.r12
  r13 := (stk 24 rfl (.inl (by decide))).trans h.r13
  r14 := (stk 32 rfl (.inl (by decide))).trans h.r14
  r15 := (stk 40 rfl (.inl (by decide))).trans h.r15
  rbp := (stk 48 rfl (.inl (by decide))).trans h.rbp
  size := sz.trans h.size
  n := (stk 144 rfl (.inr rfl)).trans h.n

theorem Frame.compact {a : Call} {s : Cpu} (h : Frame a s) : Frame a (compact layout s) := by
  have r := (compact_preserves layout s 0 (by decide) (by decide)).1
  refine h.carry (by rw [compact_ok]; exact h.ok) (compact_returned _ _) (by rw [r]) (by rw [r]) ?_
    (by rw [compact_scratch])
  intro k al hk
  exact (compact_preserves layout s k al (by simp; omega)).2

/-- One committed fragment. -/
theorem step1 {a : Call} {s : Cpu} {pc : Nat} (hf : Frame a s) (here : s.pc = pc)
    (next : (tick layout a pc s).ok = true) : Path layout a 1 s (tick layout a pc s) :=
  .step (advance_some here hf.ok hf.live next)

theorem with_pc {a : Call} {s : Cpu} (f : Frame a s) (pc : Nat) : Frame a {s with pc} :=
  f.carry f.ok rfl rfl rfl (fun _ _ _ => rfl) rfl

theorem Has.with_pc {s : Cpu} {d : Nat} {v : W} (h : Has s d v) (pc : Nat) :
    Has {s with pc} d v := h

/-- A heap store: base register other than rbp. -/
theorem step_store {a : Call} {t : Cpu} {p : Address} {r : Gpr} (hb : p.base ≠ .rbp) :
    step layout a t (Inst.store false p r) = storeHeap a t (effective t p) (t.r r) false := by
  simp [step, hb]

/-- A qword store into scratch at a proved offset. -/
theorem store_scratch {a : Call} {t : Cpu} {p : Address} {r : Gpr} {i : Nat}
    (hv : valid layout a = true) (hb : p.base ≠ .rbp) (addr : effective t p = a.base + w i)
    (sz : t.scratch.size = 2048 + 40 * a.m) (fits : i + 8 ≤ 2048 + 40 * a.m) :
    step layout a t (Inst.store false p r) = {t with scratch := writeBytes i (t.r r) 8 t.scratch} := by
  rw [step_store hb, addr, storeScratch hv t (by rw [sz]; rfl) i (t.r r) false (by simpa using fits)]
  rfl

/-- The state after a qword store into scratch. -/
def stored (t : Cpu) (o : Nat) (v : W) : Cpu := {t with scratch := writeBytes o v 8 t.scratch}

theorem stored_pc (t : Cpu) (o : Nat) (v : W) : (stored t o v).pc = t.pc := by unfold stored; rfl
theorem stored_r (t : Cpu) (o : Nat) (v : W) : (stored t o v).r = t.r := by unfold stored; rfl
theorem stored_stack (t : Cpu) (o : Nat) (v : W) : (stored t o v).stack = t.stack := by
  unfold stored; rfl
theorem stored_ok (t : Cpu) (o : Nat) (v : W) : (stored t o v).ok = t.ok := by unfold stored; rfl
theorem stored_returned (t : Cpu) (o : Nat) (v : W) : (stored t o v).returned = t.returned := by
  unfold stored; rfl
theorem stored_scratch (t : Cpu) (o : Nat) (v : W) :
    (stored t o v).scratch = writeBytes o v 8 t.scratch := by dsimp only [stored]
theorem stored_size (t : Cpu) (o : Nat) (v : W) : (stored t o v).scratch.size = t.scratch.size := by
  rw [stored_scratch, writeBytes_size]

/-- A generated store fragment `tick = shrink (step t (store p r)) pc` into scratch. -/
theorem store_tick {a : Call} {s t : Cpu} {p : Address} {r : Gpr} {i pc : Nat}
    (hv : valid layout a = true) (tk : tick layout a pc s = shrink layout (step layout a t
      (Inst.store false p r)) pc) (hb : p.base ≠ .rbp) (addr : effective t p = a.base + w i)
    (sz : t.scratch.size = 2048 + 40 * a.m) (fits : i + 8 ≤ 2048 + 40 * a.m) (fwd : pc < t.pc) :
    tick layout a pc s = stored t i (t.r r) := by
  rw [tk, store_scratch hv hb addr sz fits, shrink_fwd]
  · unfold stored; rfl
  · exact fwd

theorem w_succ (j : Nat) : w j + 1#64 = w (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [w, Nat.add_mod]

theorem w_add (m n : Nat) : w m + w n = w (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp [w, Nat.add_mod]

theorem shl_w {n k : Nat} (hk : k < 64) (h : n * 2^k < 2^64) :
    evalShiftOp .shl (w n) k = w (n * 2^k) := by
  apply BitVec.eq_of_toNat_eq
  have hn : n < 2^64 := by
    have : 1 ≤ 2^k := Nat.one_le_two_pow
    have := Nat.le_mul_of_pos_right n (show 0 < 2^k by omega)
    omega
  simp [evalShiftOp, w, Nat.mod_eq_of_lt hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h]

/-! ### Comparisons and bit extraction on small values -/

theorem toNat_w {n : Nat} (h : n < 2^64) : (w n).toNat = n := by
  simp [w, Nat.mod_eq_of_lt h]

theorem uge_w {i n : Nat} (hi : i < 2^64) (hn : n < 2^64) :
    evalCond .uge (flagsOfSub (w i) (w n)) = decide (n ≤ i) := by
  rw [Bool.eq_iff_iff]
  simp [evalCond, flagsOfSub, toNat_w hi, toNat_w hn]

theorem eq_w {i n : Nat} (hi : i < 2^64) (hn : n < 2^64) :
    evalCond .eq (flagsOfSub (w i) (w n)) = decide (i = n) := by
  simp only [evalCond, flagsOfSub]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_w hi, toNat_w hn]

theorem ne_w {i n : Nat} (hi : i < 2^64) (hn : n < 2^64) :
    evalCond .ne (flagsOfSub (w i) (w n)) = decide (i ≠ n) := by
  have h := eq_w hi hn
  simp only [evalCond] at h ⊢
  rw [h]; simp

theorem ult_bit (x y : W) : evalCond .ult (flagsOfSub x y) = x.ult y := by
  simp [evalCond, flagsOfSub, BitVec.ult]

theorem setcc_movzx (x : W) (b : Bool) :
    ((x &&& 0xffffffffffffff00#64) ||| BitVec.ofNat 64 b.toNat) &&& 255#64 = w b.toNat := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  cases b <;> simp [w]

theorem inject_w (b : Bool) : inject b = w b.toNat := by cases b <;> rfl

theorem shr63 (x : W) : evalShiftOp .shr x 63 = w (x.getLsbD 63).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [evalShiftOp, BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat]
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2^63) with h | h <;> simp [h, Nat.shiftRight_eq_div_pow] <;> omega

theorem shr_bit (x : W) {k : Nat} (hk : k < 64) :
    evalAluOp .band (evalShiftOp .shr x k) ((1#8).signExtend 64) = w (x.getLsbD k).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalAluOp, evalShiftOp, BitVec.toNat_and, BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk]
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, show ((1#8).signExtend 64).toNat = 1 from rfl,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2^k) with h | h <;> simp [h]

/-- The score moves by the outgoing edge of the last word. -/
theorem score_step {d d' : Nat} {e : Edge} (h : Delta d d' e) :
    w d + w e.p.toNat - w e.m.toNat = w d' := by
  obtain ⟨sum, _⟩ := h
  apply BitVec.eq_of_toNat_eq
  rcases e with ⟨p, m⟩
  cases p <;> cases m <;> simp_all [w, BitVec.toNat_add, BitVec.toNat_sub] <;> omega

theorem byteW_w (b : UInt8) : byteW b = w b.toNat := by
  have hb : b.toNat < 2^64 := by have := b.toNat_lt; omega
  apply BitVec.eq_of_toNat_eq
  simp [byteW, w, Nat.mod_eq_of_lt hb]

/-! ### Equality masks built one pattern byte at a time -/

theorem mask_getLsbD (xs : Bytes) (p : Nat) (v : Plane) (b : UInt8) (i : Nat) :
    (mask ⟨xs, p, v⟩ b).getLsbD i =
      (decide (i < 64) && decide (p ≤ i) && (xs[i - p]?.map (· == b)).getD false) := by
  unfold mask
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h64 : i < 64
  · by_cases hp : p ≤ i
    · have : i - p < 64 := by omega
      simp [h64, hp, this, Nat.not_lt.mpr hp]
    · simp [h64, hp, Nat.lt_of_not_le hp]
  · simp [h64]

theorem mask_nil (p : Nat) (v : Plane) (b : UInt8) : mask ⟨[], p, v⟩ b = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [mask_getLsbD]

theorem mask_snoc (xs : Bytes) (c : UInt8) (p : Nat) (v : Plane) (b : UInt8) :
    mask ⟨xs ++ [c], p, v⟩ b =
      mask ⟨xs, p, v⟩ b ||| (if c == b then 1#64 <<< (p + xs.length) else (0 : W)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit : (if c == b then 1#64 <<< (p + xs.length) else (0 : W)).getLsbD i =
      (c == b && decide (i = p + xs.length)) := by
    by_cases e : c = b
    · subst e
      simp only [beq_self_eq_true, ite_true, Bool.true_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_one, hi, decide_true]
      by_cases lo : i < p + xs.length
      · simp [lo, show i ≠ p + xs.length by omega]
      · simp [lo]; omega
    · simp [e]
  rw [BitVec.getLsbD_or, mask_getLsbD, mask_getLsbD, bit]
  rcases Nat.lt_or_ge i p with lt | ge
  · simp [Nat.not_le.mpr lt, show i ≠ p + xs.length by omega]
  rcases Nat.lt_trichotomy (i - p) xs.length with h | h | h
  · simp [hi, ge, List.getElem?_append_left h, show i ≠ p + xs.length by omega]
  · have e : i = p + xs.length := by omega
    subst e
    simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp [show i ≠ p + xs.length by omega]

/-! ### Exit -/

/-! ### The Myers word in native operand order -/

theorem xor_ones8 (x : W) : evalAluOp .bxor x ((0xff#8).signExtend 64) = ~~~x := by
  rw [show ((0xff#8).signExtend 64 : W) = BitVec.allOnes 64 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalAluOp, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not, hi,
    decide_true, Bool.xor_true, Bool.true_and]

theorem horizontal_def (v : Plane) (eq : W) (cin : Bool) :
    horizontal v eq cin =
      ⟨v.m ||| ~~~(v.p ||| ((((eq &&& v.p) + v.p + inject cin) ^^^ v.p) ||| eq)),
        v.p &&& ((((eq &&& v.p) + v.p + inject cin) ^^^ v.p) ||| eq)⟩ := rfl

theorem vertical_def (v h : Plane) (eq : W) (c : Edge) (pad : Nat) :
    vertical v h eq c pad =
      ⟨((h.m <<< 1) ||| (inject c.m <<< pad)) |||
          ~~~((eq ||| v.m) ||| ((h.p <<< 1) ||| (inject c.p <<< pad))),
        ((h.p <<< 1) ||| (inject c.p <<< pad)) &&& (eq ||| v.m)⟩ := rfl

theorem mask_congr {r r' : Block} (hx : r.x = r'.x) (hp : r.pad = r'.pad) (b : UInt8) :
    mask r b = mask r' b := by
  unfold mask; rw [hx, hp]

theorem update_fst (r : Block) (c : Edge) (b : UInt8) :
    (update r c b).1 =
      ⟨r.x, r.pad, vertical r.v (horizontal r.v (mask r b) c.m) (mask r b) c r.pad⟩ := rfl

/-- A full 64-byte word passes bit 63 of the horizontal planes. -/
theorem update_full (r : Block) (c : Edge) (b : UInt8) (hl : r.x.length = 64) :
    (update r c b).2 = ⟨(horizontal r.v (mask r b) c.m).p.getLsbD 63,
      (horizontal r.v (mask r b) c.m).m.getLsbD 63⟩ := by
  unfold update
  dsimp only
  split
  · rw [carryOut_eq_mh]
  · contradiction

/-- A partial word of `k + 1` bytes at the bottom passes bit `k`. -/
theorem update_part (r : Block) (c : Edge) (b : UInt8) (k : Nat) (hl : r.x.length = k + 1)
    (hk : k < 63) (hp : r.pad = 0) :
    (update r c b).2 = ⟨(horizontal r.v (mask r b) c.m).p.getLsbD k,
      (horizontal r.v (mask r b) c.m).m.getLsbD k⟩ := by
  unfold update
  dsimp only
  split
  · omega
  · rw [hl, incoming, hp, Nat.zero_add]
    rfl

/-- The add carry of a word with no incoming carry. -/
theorem carry_ult (t P : W) : (t + P).ult t = carryOut t P false := by
  simp [carryOut, inject, BitVec.ult]

theorem addr_native (x : W) (o k : Nat) : x + w o + BitVec.ofNat 64 k = x + w (o + k) := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 k = w k from rfl, w_add]

/-- `xh` of a word with an incoming add carry, in the operand order of the fragments. -/
theorem xh_native (P eq : W) (cin : Bool) :
    evalAluOp .bor (evalAluOp .bxor (evalAluOp .add (evalAluOp .band eq P + P) (w cin.toNat)) P) eq =
      (((eq &&& P) + P + inject cin) ^^^ P) ||| eq := by
  rw [inject_w] <;> rfl

theorem hp_native (P M X : W) :
    evalAluOp .bor M (evalAluOp .bxor (evalAluOp .bor X P) ((0xff#8).signExtend 64)) =
      M ||| ~~~(P ||| X) := by
  rw [xor_ones8]
  show M ||| ~~~(X ||| P) = _
  rw [BitVec.or_comm X P]

theorem shift_native (x : W) (c : Bool) :
    evalAluOp .bor (evalShiftOp .shl x 1) (w c.toNat) = shiftIn x c 0 := by
  unfold shiftIn
  rw [BitVec.shiftLeft_zero, ← inject_w] <;> rfl

def endPC : Nat := 1917

def restored (a : Call) (t : Cpu) : Bool :=
  t.ok && t.pc == endPC && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
  t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
  t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
  t.r .r15 == a.regs .r15

/-! ### Table and plane layout -/

/-- Pattern bytes of word `k`. -/
def block (a : Call) (k : Nat) : Bytes := (a.x.drop (64*k)).take 64

/-- Byte offset of the interleaved planes inside scratch. -/
def stbase (a : Call) : Nat := 2048 * words a

/-- The equality table of every letter and word. -/
def Masks (a : Call) (buf : Buf) : Prop :=
  ∀ (b : UInt8), b ∈ a.y → ∀ (k : Nat), k < words a →
    loadBytes buf (8 * (b.toNat * words a + k)) 8 = some (mask ⟨block a k, 0, ⟨0, 0⟩⟩ b)

/-- Scratch holds the planes of each word of `rs`. -/
def Planes (a : Call) (buf : Buf) (rs : List Block) : Prop :=
  rs.length = words a ∧ ∀ (k : Nat) (r : Block), rs[k]? = some r →
    r.x = block a k ∧ r.pad = 0 ∧ loadBytes buf (stbase a + 16*k) 8 = some r.v.p ∧
    loadBytes buf (stbase a + 16*k + 8) 8 = some r.v.m

/-! ### Cut-point contracts -/

structure Setup (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0xca
  two : 2 ≤ a.m
  m : Has s 16 (w a.m)
  yb : Has s 56 a.yptr
  xb : s.r .r10 = a.xptr
  base : s.r .r15 = a.base

structure Cleared (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x192
  two : 2 ≤ a.m
  m : Has s 16 (w a.m)
  yb : Has s 56 a.yptr
  ws : Has s 32 (w (words a))
  top : Has s 64 (w ((a.m - 1) % 64))
  xb : s.r .r10 = a.xptr
  base : s.r .r15 = a.base
  zero : ∀ (b : UInt8) (k : Nat), k < words a → (48 ≤ a.n ∨ b ∈ a.x ∨ b ∈ a.y) →
    loadBytes s.scratch (8 * (b.toNat * words a + k)) 8 = some 0

structure Multi (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x34d
  ws : Has s 32 (w (words a))
  top : Has s 64 (w ((a.m - 1) % 64))
  yb : Has s 56 a.yptr
  score : Has s 48 (w a.m)
  base : s.r .r15 = a.base
  st : s.r .r9 = a.base + w (stbase a)
  masks : Masks a s.scratch
  planes : Planes a s.scratch (start a.x)

structure Done (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x762
  score : Has s 48 (w (D a.x a.y))

structure Exiting (a : Call) (s : Cpu) (v : W) : Prop extends Frame a s where
  pc : s.pc = 0x76a
  ret : Has s 88 v

/-! ### Worked example: the score handoff at 0x762 -/

theorem done_run {a : Call} {s : Cpu} (h : Done a s) :
    ∃ t, Path layout a 1 s t ∧ Exiting a t (w (D a.x a.y)) := by
  have hf := h.toFrame
  have score : s.stack 96 = some (w (D a.x a.y)) := h.score
  have ok : (tick layout a 1890 s).ok = true := by
    rw [tick762, s762_ok, hf.ok, hf.inFrame (d := 48) (by decide) (by decide) (by decide),
      hf.inFrame (d := 88) (by decide) (by decide) (by decide), score]
    rfl
  refine ⟨_, step1 hf h.pc ok, ?_⟩
  rw [tick762] at ok ⊢
  refine ⟨hf.carry ok (s762_returned a s) (s762_keep a s .rsp (by decide))
    (s762_keep a s .rbp (by decide)) (fun k _ hk => s762_stack_keep a s k (by omega))
    (by rw [s762_scratch]), s762_pc a s, ?_⟩
  show (s762 a s).stack 136 = some (w (D a.x a.y))
  rw [s762_slot136, Cpu.slot, score]
  rfl

end NobleByteLev.Myers.Native
