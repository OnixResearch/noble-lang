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
/-- The image strictly binds to its raw bytes and refines the source program under
the lowering's hints (with every sync segment bounded by `codes.length`). -/
theorem validated :
    validateBound layout (NobleNative.imageBytes layout.image) hints source 1000000 = true := by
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

/-- An image `validateBound` accepts against this source program:
1. Strictly binds `L.image` to `loaderBytes` (`ImageBound L loaderBytes = true`).
2. Executes within the computable fragment bound `fragBound L (myersSourceBound a.m a.n)`
   and exact inclusive native-instruction bound `insnBound L (myersSourceBound a.m a.n)`
   derived from the ONE shared source bound `source_measure_bound`.
3. Returns the optimal edit distance `D a.x a.y` with frame restored.
4. Preserves all caller-visible read-only regions (16-byte header + input buffer)
   byte-for-byte unchanged via `FinalMem`, without claiming private spill-frame bytes
   are unchanged. -/
theorem distance_run {L : NobleNative.Layout} {loaderBytes : List UInt8} {H : Hints} {fuel : Nat}
    {fc : Layout}
    (hval : validateBound L loaderBytes H source fuel = true) (hf : L.frame = fc.frame)
    (hs : ∀ m, fc.space m = 2048 + 40 * m) {a : Call} (hv : valid fc a = true) :
    let rc := toCall (contract.space a.m) a
    let Smax := myersSourceBound a.m a.n
    NobleNative.imageBytes L.image = loaderBytes ∧
    NobleNative.ImageBound L loaderBytes = true ∧
    ∃ t insns,
      (∀ f, NobleNative.fragBound L Smax ≤ f →
        NobleNative.execRegionInsns L rc f (NobleNative.entry rc) = some (t, insns)) ∧
      (∀ f, NobleNative.fragBound L Smax ≤ f →
        NobleNative.runMachine L rc f (NobleNative.entry rc) = some t) ∧
      insns ≤ NobleNative.insnBound L Smax ∧
      restored a t = true ∧
      (t.r .rax).toNat = D a.x a.y ∧
      Optimal a.x a.y (t.r .rax).toNat ∧
      (∀ p o, NobleNative.locate rc.regions 0 p.toNat 1 = some (o, false) →
        NobleNative.callerVisibleMem rc t.heap p = NobleNative.callerVisibleMem rc rc.heap0 p) := by
  intro rc Smax
  have hsp : contract.space a.m = fc.space a.m := (hs a.m).symm
  have hv0 : valid contract a = true := valid_frame_mono (L := fc) hsp (Nat.zero_le _) hv
  have hv' : NobleNative.valid L rc = true := by
    show NobleNative.valid L (toCall (contract.space a.m) a) = true
    rw [hsp]; exact toCall_valid (L := fc) hf hv (by rw [hs]; omega)
  have spec := source_spec hv0 (memOf_lev hv0)
  have hS : sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf rc) ≤ Smax :=
    source_measure_bound hv0 (memOf rc)
  obtain ⟨hbytes, hib, u, insns, hexec, hrun, hinsns, ret⟩ :=
    validate_run_bound hval hv' (memOf_callMem hv') spec.2
  have hfrag_mono : NobleNative.fragBound L
      (sourceMeasure source (rc.regs .rdi) (rc.regs .rsi) (rc.regs .rdx) (rc.regs .rcx) (memOf rc)) ≤
      NobleNative.fragBound L Smax := by
    simp only [NobleNative.fragBound, show rc.regs = a.regs from rfl]
    have := Nat.mul_le_mul_left (NobleNative.layoutConstants L).maxStepFrags hS
    omega
  have hinsn_mono : NobleNative.insnBound L
      (sourceMeasure source (rc.regs .rdi) (rc.regs .rsi) (rc.regs .rdx) (rc.regs .rcx) (memOf rc)) ≤
      NobleNative.insnBound L Smax := by
    simp only [NobleNative.insnBound, show rc.regs = a.regs from rfl]
    have := Nat.mul_le_mul_left (NobleNative.layoutConstants L).insnPerSeg hS
    omega
  have val : (NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx)
      (a.regs .rcx) (memOf rc)).1 = w (D a.x a.y) := by
    unfold NobleBoundedBreakSem.evalSWBreakProg
    rw [evalG_agree rc source.body _ _ ⟨fun _ => false, true⟩]
    exact spec.1
  rw [show rc.regs = a.regs from rfl, val] at ret
  have rax : (u.r .rax).toNat = D a.x a.y := by rw [ret.rax, toNat_w (distance_lt hv0)]
  refine ⟨hbytes, hib, u, insns,
    fun f hf => hexec f (Nat.le_trans hfrag_mono hf),
    fun f hf => hrun f (Nat.le_trans hfrag_mono hf),
    Nat.le_trans hinsns hinsn_mono, ?_, rax, ?_, ret.mem.ro_heap⟩
  · simp [restored, ret.ok, ret.ret, ret.rsp, ret.rbx, ret.rbp, ret.r12, ret.r13, ret.r14, ret.r15,
      rc, toCall, NobleNative.Call.sp, Call.sp]
  · rw [rax]
    exact D_optimal a.x a.y

/-- The byte-levenshtein/v1 contract at this build's 176-byte frame (128 B spill locals + 48 B pushes). -/
def frameContract : Layout := ⟨[], 128, fun m => 2048 + 40 * m⟩

/-- Spilling-kernel confirmation: regalloc Myers has 128 bytes of private spill locals
and a 176-byte total stack frame. -/
theorem spilling_frame_extent : layout.locals = 128 ∧ layout.frame = 176 := ⟨rfl, rfl⟩

/-- Every valid call to regalloc Myers (spilling kernel, 128 B locals / 176 B frame):
- strictly binds the 2,195 B image to `imageBytes layout.image`,
- returns the optimal edit distance within the computable inclusive native-instruction
  bound derived from the shared `myersSourceBound`,
- restores the callee-saved registers and stack pointer, and
- preserves caller-visible read-only regions (header + input) unchanged. -/
theorem valid_run {a : Call} (hv : valid frameContract a = true) :
    let rc := toCall (contract.space a.m) a
    let Smax := myersSourceBound a.m a.n
    NobleNative.ImageBound layout (NobleNative.imageBytes layout.image) = true ∧
    ∃ t insns,
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.runMachine layout rc f (NobleNative.entry rc) = some t) ∧
      insns ≤ NobleNative.insnBound layout Smax ∧
      restored a t = true ∧
      (t.r .rax).toNat = D a.x a.y ∧
      Optimal a.x a.y (t.r .rax).toNat ∧
      (∀ p o, NobleNative.locate rc.regions 0 p.toNat 1 = some (o, false) →
        NobleNative.callerVisibleMem rc t.heap p = NobleNative.callerVisibleMem rc rc.heap0 p) :=
  (distance_run validated rfl (fun _ => rfl) hv).2

end NobleByteLev.Myers.Reg
