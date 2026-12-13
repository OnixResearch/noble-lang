import NobleRegMyersSrcComplete

/-!
Every valid call to the regalloc build of the Myers kernel
(`kernels/search/levenshtein.nssa`, `compile-store-world-regalloc`) returns the
edit distance. `validated` checks the decoded image against the lowering's
source program by kernel evaluation of `NobleNativeRefine.validate`;
`validate_run` turns that into a `NobleRegionMachine` run, over the call's
byte-levenshtein/v1 regions (`NobleByteLevRegions.toCall`), returning the
source's result; and `source_spec` shows the source program computes the
distance with every access inside those regions. `distance_run` does this for
any image `validate` accepts against this source program, so another
lowering of the same source needs only its own `validated`.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Reg
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleNative.Refine
open NobleByteLev.Myers NobleByteLev

set_option maxRecDepth 100000 in
/-- The image refines the source program under the lowering's hints. -/
theorem validated : validate layout (NobleNative.program layout) hints source 1000000 = true := by
  decide +kernel

/-- Returns to the caller with the stack pointer and callee-saved registers restored. -/
def restored (a : Call) (t : NobleNative.Cpu) : Bool :=
  t.ok && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
  t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
  t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
  t.r .r15 == a.regs .r15

private theorem distance_lt {a : Call} (hv : valid contract a = true) : D a.x a.y < 2^64 := by
  obtain ⟨hx, hy, _, hn⟩ := valid_extent hv
  have := bounded_cell a.x a.y (by omega) (by omega)
  omega

/-- An image `validate` accepts against this source program returns the edit distance on
every call the byte-levenshtein/v1 contract `fc` accepts, when `fc` has the image's frame. -/
theorem distance_run {L : NobleNative.Layout} {H : Hints} {fuel : Nat} {fc : Layout}
    (hval : validate L (NobleNative.program L) H source fuel = true) (hf : L.frame = fc.frame)
    (hs : ∀ m, fc.space m = 2048 + 40 * m) {a : Call} (hv : valid fc a = true) :
    ∃ N t, (∀ f, N ≤ f → NobleNative.runMachine L (toCall (contract.space a.m) a) f
        (NobleNative.entry (toCall (contract.space a.m) a)) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := by
  have hsp : contract.space a.m = fc.space a.m := (hs a.m).symm
  have hv0 : valid contract a = true := valid_frame_mono (L := fc) hsp (Nat.zero_le _) hv
  have hv' : NobleNative.valid L (toCall (contract.space a.m) a) = true := by
    rw [hsp]; exact toCall_valid (L := fc) hf hv (by rw [hs]; omega)
  have spec := source_spec hv0 (memOf_lev hv0)
  obtain ⟨N, u, run, ret⟩ := validate_run hval rfl hv' (memOf_callMem hv') spec.2
  have val : (NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx)
      (a.regs .rcx) (memOf (toCall (contract.space a.m) a))).1 = w (D a.x a.y) := by
    unfold NobleBoundedBreakSem.evalSWBreakProg
    rw [evalG_agree (toCall (contract.space a.m) a) source.body _ _ ⟨fun _ => false, true⟩]
    exact spec.1
  rw [show (toCall (contract.space a.m) a).regs = a.regs from rfl, val] at ret
  have rax : (u.r .rax).toNat = D a.x a.y := by rw [ret.rax, toNat_w (distance_lt hv0)]
  refine ⟨N, u, run, ?_, rax, ?_⟩
  · simp [restored, ret.ok, ret.ret, ret.rsp, ret.rbx, ret.rbp, ret.r12, ret.r13, ret.r14, ret.r15,
      toCall, NobleNative.Call.sp, Call.sp]
  · rw [rax]
    exact D_optimal a.x a.y

/-- The byte-levenshtein/v1 contract at this build's 176-byte frame. -/
def frameContract : Layout := ⟨[], 128, fun m => 2048 + 40 * m⟩

/-- Every valid call returns the edit distance, restoring the callee-saved registers and the
stack pointer, and the result is optimal. -/
theorem valid_run {a : Call} (hv : valid frameContract a = true) :
    ∃ N t, (∀ f, N ≤ f → NobleNative.runMachine layout (toCall (contract.space a.m) a) f
        (NobleNative.entry (toCall (contract.space a.m) a)) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat :=
  distance_run validated rfl (fun _ => rfl) hv

end NobleByteLev.Myers.Reg
