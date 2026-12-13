import NobleRegMyersSrcComplete

/-!
Every valid call to the regalloc build of the Myers kernel
(`kernels/search/levenshtein.nssa`, `compile-store-world-regalloc`) returns the
edit distance. `validated` checks the decoded image against the lowering's
source program by kernel evaluation of `NobleNativeRefine.validate`;
`validate_run` turns that into a native run returning the source's result,
and `source_spec` shows the source program computes the distance with every
access inside the call's regions.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Refine
open NobleByteLev.Myers NobleByteLev
open NobleMemSem (readU64 writeU64)

set_option maxRecDepth 100000 in
/-- The image refines the source program under the lowering's hints. -/
theorem validated : validate layout (program layout) hints source 1000000 = true := by decide +kernel

/-- Returns to the caller with the stack pointer and callee-saved registers restored. -/
def restored (a : Call) (t : Cpu) : Bool :=
  t.ok && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
  t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
  t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
  t.r .r15 == a.regs .r15

/-! ### A source memory for the call -/

/-- The input bytes at their addresses, zero elsewhere. -/
def inputMem (a : Call) : SMem := fun q =>
  if h : a.io.toNat ≤ q.toNat ∧ q.toNat - a.io.toNat < a.input.size then a.input[q.toNat - a.io.toNat]
  else 0

/-- The header words over the input. -/
def callMem (a : Call) : SMem := writeU64 (writeU64 (inputMem a) (a.ctx + 8) (w a.yo)) a.ctx (w a.xo)

theorem readU64_frame (m m' : SMem) (p : W) (h : ∀ k, k < 8 → m' (p + w k) = m (p + w k)) :
    readU64 m' p = readU64 m p := by
  rw [readU64_bytes, readU64_bytes, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem callMem_ok {a : Call} (hv : valid layout a = true) : CallMem a (callMem a) := by
  have hc := valid_ctx hv
  have hio := valid_io hv
  have hap : a.ctx.toNat + (16 + layout.space a.m) ≤ a.io.toNat ∨ a.io.toNat + a.input.size ≤ a.ctx.toNat := by
    have h := valid_apart hv
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  have h8 : (a.ctx + 8).toNat = a.ctx.toNat + 8 := toNat_add_w (k := 8) (by omega)
  refine ⟨NobleMemSem.readU64_writeU64_same _ _ _, ?_, ?_⟩
  · unfold callMem
    rw [readU64_frame _ (writeU64 (writeU64 (inputMem a) (a.ctx + 8) (w a.yo)) a.ctx (w a.xo)) (a.ctx + 8)
      fun k hk => writeU64_other _ _ _ _ (ne_add_w (by omega) (by rw [toNat_add_w (by omega), h8]; omega))]
    exact NobleMemSem.readU64_writeU64_same _ _ _
  · intro i hi
    have hq : (a.io + w i).toNat = a.io.toNat + i := toNat_add_w (by omega)
    unfold callMem
    rw [writeU64_other _ _ _ _ (ne_add_w (by omega) (by rw [hq]; omega)),
      writeU64_other _ _ _ _ (ne_add_w (by rw [h8]; omega) (by rw [hq, h8]; omega))]
    unfold inputMem
    simp only [hq, Nat.add_sub_cancel_left, Nat.le_add_right, hi, and_self, ↓reduceDIte]

/-! ### Every valid call -/

private theorem distance_lt {a : Call} (hv : valid layout a = true) : D a.x a.y < 2^64 := by
  obtain ⟨hx, hy, _, hn⟩ := valid_extent hv
  have := bounded_cell a.x a.y (by omega) (by omega)
  omega

/-- Every valid call returns the edit distance, restoring the callee-saved registers and the
stack pointer, and the result is optimal. -/
theorem valid_run {a : Call} (hv : valid layout a = true) :
    ∃ N t, (∀ f, N ≤ f → runMachine layout a f (entry layout a) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := by
  have hm := callMem_ok hv
  have spec := source_spec hv hm
  obtain ⟨N, u, run, ret⟩ := validate_run validated rfl hv hm spec.2
  have val : (NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx)
      (a.regs .rcx) (callMem a)).1 = w (D a.x a.y) := by
    unfold NobleBoundedBreakSem.evalSWBreakProg
    rw [evalG_agree a (layout.space a.m) source.body _ _ ⟨fun _ => false, true⟩]
    exact spec.1
  rw [val] at ret
  have rax : (u.r .rax).toNat = D a.x a.y := by rw [ret.rax, toNat_w (distance_lt hv)]
  refine ⟨N, u, run, ?_, rax, ?_⟩
  · simp [restored, ret.ok, ret.ret, ret.rsp, ret.rbx, ret.rbp, ret.r12, ret.r13, ret.r14, ret.r15]
  · rw [rax]
    exact D_optimal a.x a.y

end NobleByteLev.Myers.Reg
