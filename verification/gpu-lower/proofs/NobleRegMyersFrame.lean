import NobleMyersModel
import NobleRegMyersRuns
import NobleRegMyersSkeleton

/-!
Contracts for the native proof of the regalloc build of
`kernels/search/levenshtein.nssa`. `NobleRegMyersRuns` states every planned
symbolic run of the exact image and `NobleRegMyersSkeleton` the lowering's
value locations; this module fixes the frame kept between the prologue and
the epilogue and the states at the cut points:

* `Setup`   at 0x0e8: two or more pattern bytes, pointers and lengths in place;
* `Cleared` at 0x1e3: the equality table words that are later read are zero;
* `Multi`   at 0x3e6: two or more words, masks and initial planes in scratch;
* `Done`    at 0x875: the score slot holds the edit distance;
* `Exiting` at 0x87d: the return slot holds the result.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev

/-- Kept by every fragment between the prologue and the epilogue: the
prologue's frame and the text length (slot 3). -/
structure Frame (a : Call) (s : Cpu) : Prop extends Saved a s where
  n : Has s 88 (w a.n)

/-- The end of a symbolic run that writes neither `rsp`, `rbp`, a pushed
register nor the length slot keeps the frame. -/
theorem Frame.run {a : Call} {s t : Cpu} {R : List Gpr} {K : List Nat} (h : Frame a s)
    (ok : t.ok = true) (live : t.returned = none) (regs : ∀ r, r ∉ R → t.r r = s.r r)
    (keep : ∀ k, k % 8 = 0 → k ≤ layout.frame → k ∉ K → t.stack k = s.stack k)
    (scr : t.scratch.size = s.scratch.size)
    (hR : Gpr.rsp ∉ R ∧ Gpr.rbp ∉ R := by decide)
    (hK : ∀ k ∈ K, 48 < k ∧ k ≠ 136 := by decide) : Frame a t where
  toSaved := h.toSaved.carry ok live (regs .rsp hR.1) (regs .rbp hR.2)
    (fun k al hk => keep k al (by simp only [layout_frame]; omega) fun hm => by
      have := (hK k hm).1; omega) scr
  n := (keep 136 rfl (by decide) fun hm => (hK 136 hm).2 rfl).trans h.n

theorem size_writes (o : Nat) (v : W) (n : Nat) (buf : Buf) :
    (writeBytes o v n buf).size = buf.size := writeBytes_size o v n buf

/-! ### The Myers words in the operand order of the run -/

theorem or_swap (M X P : W) : M ||| ~~~(X ||| P) = M ||| ~~~(P ||| X) := by
  rw [BitVec.or_comm X P]

theorem h0p (v : Plane) (eq : W) :
    v.m ||| ((((((eq &&& v.p) + v.p) ^^^ v.p) ||| eq) ||| v.p) ^^^ 0xffffffffffffffff#64) =
      (horizontal v eq false).p := by
  rw [xor_lit, horizontal_def, show inject false = 0#64 from rfl, BitVec.add_zero, or_swap]

theorem h0m (v : Plane) (eq : W) :
    v.p &&& ((((eq &&& v.p) + v.p) ^^^ v.p) ||| eq) = (horizontal v eq false).m := by
  rw [horizontal_def, show inject false = 0#64 from rfl, BitVec.add_zero]

theorem h1p (v : Plane) (eq : W) (c : Bool) :
    v.m ||| (((((((eq &&& v.p) + v.p) + w c.toNat) ^^^ v.p) ||| eq) ||| v.p) ^^^
      0xffffffffffffffff#64) = (horizontal v eq c).p := by
  rw [xor_lit, horizontal_def, inject_w, or_swap]

theorem h1m (v : Plane) (eq : W) (c : Bool) :
    v.p &&& (((((eq &&& v.p) + v.p) + w c.toNat) ^^^ v.p) ||| eq) = (horizontal v eq c).m := by
  rw [horizontal_def, inject_w]

/-- Word 0's add carry, as `setb` and `movzbl` leave it. -/
theorem carry0 (v : Plane) (eq : W) :
    ((((eq &&& v.p) + v.p) &&& 0xffffffffffffff00#64) |||
      BitVec.ofNat 64 (evalCond .ult (flagsOfSub ((eq &&& v.p) + v.p) (eq &&& v.p))).toNat) &&& 255#64 =
      w ((horizontal v eq false).m.getLsbD 63).toNat := by
  rw [setcc_movzx, ult_bit, carry_ult, carryOut_eq_mh]

theorem v0p (v h : Plane) (eq : W) :
    evalShiftOp .shl h.m 1 ||| (((eq ||| v.m) ||| (evalShiftOp .shl h.p 1 ||| 0x1#64)) ^^^
      0xffffffffffffffff#64) = (vertical v h eq first 0).p := by
  rw [xor_lit, vertical_def, show inject first.m <<< 0 = 0#64 from rfl,
    show inject first.p <<< 0 = 0x1#64 from rfl, BitVec.or_zero]
  rfl

theorem v0m (v h : Plane) (eq : W) :
    (evalShiftOp .shl h.p 1 ||| 0x1#64) &&& (eq ||| v.m) = (vertical v h eq first 0).m := by
  rw [vertical_def, show inject first.p <<< 0 = 0x1#64 from rfl]
  rfl

theorem v1p (v h : Plane) (eq : W) (cp cm : Bool) :
    (evalShiftOp .shl h.m 1 ||| w cm.toNat) ||| (((eq ||| v.m) ||| (evalShiftOp .shl h.p 1 |||
      w cp.toNat)) ^^^ 0xffffffffffffffff#64) = (vertical v h eq ⟨cp, cm⟩ 0).p := by
  simp only [xor_lit, vertical_def, BitVec.shiftLeft_zero, inject_w]
  rfl

theorem v1m (v h : Plane) (eq : W) (cp cm : Bool) :
    (evalShiftOp .shl h.p 1 ||| w cp.toNat) &&& (eq ||| v.m) = (vertical v h eq ⟨cp, cm⟩ 0).m := by
  simp only [vertical_def, BitVec.shiftLeft_zero, inject_w]
  rfl

theorem probe (x : W) {k : Nat} (hk : k < 64) :
    evalShiftOp .shr x (w k).toNat &&& 0x1#64 = w (x.getLsbD k).toNat := by
  rw [toNat_w (by omega)]
  exact shr_bit x hk

/-- A word's add carry with an incoming carry: the two `setb` bits ORed. -/
theorem carry_in (v : Plane) (eq : W) (c : Bool) :
    ((((eq &&& v.p) &&& 0xffffffffffffff00#64) |||
        BitVec.ofNat 64 (evalCond .ult (flagsOfSub ((eq &&& v.p) + v.p) (eq &&& v.p))).toNat) &&&
          255#64) |||
      ((((((eq &&& v.p) + v.p) + w c.toNat) &&& 0xffffffffffffff00#64) |||
        BitVec.ofNat 64 (evalCond .ult (flagsOfSub (((eq &&& v.p) + v.p) + w c.toNat)
          ((eq &&& v.p) + v.p))).toNat) &&& 255#64) =
      w ((horizontal v eq c).m.getLsbD 63).toNat := by
  rw [setcc_movzx, setcc_movzx, ult_bit, ult_bit, ← carryOut_eq_mh]
  show evalAluOp .bor (w _) (w _) = _
  rw [or_bits]
  simp only [carryOut, inject_w]

/-! ### Cut-point contracts -/

structure Setup (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0xe8
  two : 2 ≤ a.m
  m : s.r .r11 = w a.m
  xb : s.r .rbx = a.xptr
  yb : Has s 96 a.yptr
  base : Has s 24 a.base

structure Cleared (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x1e3
  two : 2 ≤ a.m
  m : s.r .r11 = w a.m
  xb : s.r .rbx = a.xptr
  yb : Has s 96 a.yptr
  base : Has s 24 a.base
  ws : Has s 32 (w (words a))
  top : Has s 112 (w ((a.m - 1) % 64))
  zero : ∀ (b : UInt8) (k : Nat), k < words a → (48 ≤ a.n ∨ b ∈ a.x ∨ b ∈ a.y) →
    loadBytes s.scratch (8 * (b.toNat * words a + k)) 8 = some 0

structure Multi (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x3e6
  ws : Has s 32 (w (words a))
  top : Has s 112 (w ((a.m - 1) % 64))
  yb : Has s 96 a.yptr
  base : Has s 24 a.base
  score : Has s 72 (w a.m)
  st : s.r .r9 = a.base + w (stbase a)
  masks : Masks a s.scratch
  planes : Planes a s.scratch (start a.x)

structure Done (a : Call) (s : Cpu) : Prop extends Frame a s where
  pc : s.pc = 0x875
  score : Has s 72 (w (D a.x a.y))

structure Exiting (a : Call) (s : Cpu) (v : W) : Prop extends Frame a s where
  pc : s.pc = 0x87d
  ret : Has s 128 v

/-! The cut points are loop exits and the epilogue of the skeleton; their
contracts keep exactly the slots the lowering reports live, where it reports
them. -/

example {a : Call} {s : Cpu} (h : Cleared a s) :
    Loop3.Exit a s ⟨w a.m, w a.n, a.xptr, a.yptr, a.base, w (words a), w ((a.m - 1) % 64)⟩ :=
  { h.toSaved with
    pc := h.pc, s2 := h.m, s3 := h.n, s26 := h.xb, s27 := h.yb, s28 := h.base
    s36 := h.ws, s38 := h.top }

example {a : Call} {s : Cpu} (h : Multi a s) :
    Loop7.Exit a s ⟨w a.n, a.yptr, a.base, w (words a), w ((a.m - 1) % 64), w a.m,
      a.base + w (stbase a)⟩ :=
  { h.toSaved with
    pc := h.pc, s3 := h.n, s27 := h.yb, s28 := h.base, s36 := h.ws, s38 := h.top
    s53 := h.score, s97 := h.st }

example {a : Call} {s : Cpu} (h : Done a s) : Loop9.Exit a s ⟨w (D a.x a.y)⟩ :=
  { h.toSaved with pc := h.pc, s53 := h.score }

example {a : Call} {s : Cpu} {v : W} (h : Exiting a s v) : Ret a s v :=
  { h.toSaved with pc := h.pc, ret := h.ret }

def endPC : Nat := 2195

def restored (a : Call) (t : Cpu) : Bool :=
  t.ok && t.pc == endPC && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
  t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
  t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
  t.r .r15 == a.regs .r15

theorem done_run {a : Call} {s : Cpu} (h : Done a s) :
    ∃ t, Path layout a 1 s t ∧ Exiting a t (w (D a.x a.y)) := by
  obtain ⟨t, p, pc, ok, live, rax, regs, slot, keep, scr⟩ :=
    run_handoff h.bp h.sp h.ok h.live h.pc h.score.isSome
  refine ⟨t, p, h.toFrame.run ok live regs keep (by rw [scr]), pc, ?_⟩
  show t.stack 176 = _
  rw [slot, h.score.val]

end NobleByteLev.Myers.Reg
