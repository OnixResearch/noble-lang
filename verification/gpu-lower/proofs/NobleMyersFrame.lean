import NobleMyersModel
import NobleMyersSteps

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

/-- A generated store fragment `tick = shrink (step t (store p r)) pc` into scratch. -/
theorem store_tick {a : Call} {s t : Cpu} {p : Address} {r : Gpr} {i pc : Nat}
    (hv : valid layout a = true) (tk : tick layout a pc s = shrink layout (step layout a t
      (Inst.store false p r)) pc) (hb : p.base ≠ .rbp) (addr : effective t p = a.base + w i)
    (sz : t.scratch.size = 2048 + 40 * a.m) (fits : i + 8 ≤ 2048 + 40 * a.m) (fwd : pc < t.pc) :
    tick layout a pc s = stored t i (t.r r) := by
  rw [tk, store_scratch hv hb addr sz fits, shrink_fwd]
  · unfold stored; rfl
  · exact fwd

def endPC : Nat := 1917

def restored (a : Call) (t : Cpu) : Bool :=
  t.ok && t.pc == endPC && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
  t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
  t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
  t.r .r15 == a.regs .r15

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
