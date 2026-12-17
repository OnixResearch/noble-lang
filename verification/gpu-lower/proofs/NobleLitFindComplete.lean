import NobleNativeRefineWalk
import NobleLitFindSrc

/-!
The regalloc build of `kernels/search/literal_find.nssa` refines its source
program. Its call contract differs from byte-levenshtein/v1: two read-only
regions (a 72-byte context holding the needle, and a haystack whose length
the caller passes in `rcx`), no scratch, and a 96-byte frame under five
saved registers. The validator and its soundness proof are the same ones the
Myers kernel uses; only the image, its location report and the source
program are this kernel's.

`refines` holds for every call whose regions the region machine accepts:
when the source run keeps its accesses inside those regions, the native run
returns the source's result and restores the frame. `NobleLitFindSrc` proves
the source run does so for every `call` with a 72-byte context and the
haystack length in `rcx`, so `find_run` needs no assumption about the source.
-/
set_option autoImplicit false
namespace NobleSearch.LiteralFind
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative NobleNative.Refine

set_option maxRecDepth 100000 in
/-- The image strictly binds to its raw bytes and refines the source program under
the lowering's hints. -/
theorem validated :
    validateBound layout (imageBytes layout.image) hints source 1000000 = true := by
  decide +kernel

/-- Every call the region machine accepts, whose source run stays inside the
call's regions, strictly binds the image, executes within the computable fragment
and inclusive native-instruction bounds, returns the source program's result with
the frame restored, and satisfies the caller-visible final-memory relation. -/
theorem refines {a : Call} (hv : valid layout a = true)
    (hok : (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true) :
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let res := NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
      (a.regs .rdx) (a.regs .rcx) (memOf a)
    let init := (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.init
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout S ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout S ∧
      Returned a res.1 (memOf a) res.2 init u :=
  (validate_run_bound validated hv (memOf_callMem hv) hok).2

/-- Every literal_find call with a 72-byte context and the haystack length in `rcx`, in regions
the machine accepts, returns the source program's result with the frame restored,
strict image binding, computable inclusive native-instruction bound, and caller-visible
read-only region preservation (`ctx` and `hay` unchanged). -/
theorem find_run {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    let a := call regs stk ctx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let res := NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
      (a.regs .rdx) (a.regs .rcx) (memOf a)
    let init := (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.init
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout S ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout S ∧
      Returned a res.1 (memOf a) res.2 init u :=
  refines hv (safe hv hctx hrcx)

/-- Exact first-match behavioral correctness for the `1,026 B` regalloc-lowered native x86-64
`literal_find` image (`NobleLitFindBytes.image`): for every valid call with a 72-byte context
and `rcx = hay.size`, native execution strictly binds its image bytes, halts within computable
`fragBound` and `insnBound` (zero existential fuel), restores `rsp` and all callee-saved
registers, preserves read-only `ctx` and `hay` byte-for-byte, AND returns
`Spec.litFindAbiSpec ctx.toList hay.toList (regs .rdx)` in `RAX`. -/
theorem find_run_first_match {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    let a := call regs stk ctx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let expected := Spec.litFindAbiSpec ctx.toList hay.toList (regs .rdx)
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout S ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout S ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = expected ∧
      u.r .rsp = a.sp + 8 ∧
      u.r .rbx = a.regs .rbx ∧
      u.r .rbp = a.regs .rbp ∧
      u.r .r12 = a.regs .r12 ∧
      u.r .r13 = a.regs .r13 ∧
      u.r .r14 = a.regs .r14 ∧
      u.r .r15 = a.regs .r15 ∧
      (∀ p o, locate a.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem a u.heap p = callerVisibleMem a a.heap0 p) ∧
      (∀ k (hk : k < ctx.size), callerVisibleMem a u.heap (regs .rdi + w k) = some ctx[k]) ∧
      (∀ k (hk : k < hay.size), callerVisibleMem a u.heap (regs .rsi + w k) = some hay[k]) := by
  intro a S expected
  obtain ⟨hib, u, insns, hexec, hrun, hinsns, ret⟩ := find_run hv hctx hrcx
  have hfm := Spec.lit_find_source_first_match hv hctx hrcx
  refine ⟨hib, u, insns, hexec, hrun, hinsns,
    ret.ok, ret.ret, ?_, ret.rsp, ret.rbx, ret.rbp, ret.r12, ret.r13, ret.r14, ret.r15,
    ret.mem.ro_heap, ?_, ?_⟩
  · rw [ret.rax, hfm.1]
  · intro k hk
    rw [ret.mem.ro_heap (regs .rdi + w k) k (Spec.locate_ctx hv hk),
      Spec.callerVisibleMem_ctx0 hv hk]
  · intro k hk
    rw [ret.mem.ro_heap (regs .rsi + w k) (ctx.size + k) (Spec.locate_hay hv hk),
      Spec.callerVisibleMem_hay0 hv hk]

/-- Direct first-match behavioral corollary for well-formed search calls (`op = 1#64`,
`hay.size ≤ 65536`, `1 ≤ nlen ≤ 64`): `RAX` holds `BitVec.ofNat 64 (Spec.firstMatchIndex needle hay)`
when a match exists (strictly minimal), or `BitVec.ofInt 64 (-2)` when no match exists. -/
theorem find_run_search_exact {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) (hop : regs .rdx = 1#64)
    (hL : hay.size ≤ 65536)
    (hN1 : 1 ≤ (Spec.litFindReadU64Le ctx.toList).toNat)
    (hN : (Spec.litFindReadU64Le ctx.toList).toNat ≤ 64) :
    let a := call regs stk ctx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let needle := Spec.litFindNeedle ctx.toList
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      ((Spec.firstMatchIndex needle hay.toList < hay.size ∧
        u.r .rax = BitVec.ofNat 64 (Spec.firstMatchIndex needle hay.toList) ∧
        Spec.litFindMatchAt needle hay.toList (Spec.firstMatchIndex needle hay.toList) ∧
        ∀ k < Spec.firstMatchIndex needle hay.toList, ¬ Spec.litFindMatchAt needle hay.toList k) ∨
       (Spec.firstMatchIndex needle hay.toList = hay.size ∧
        u.r .rax = BitVec.ofInt 64 (-2) ∧
        ∀ k, ¬ Spec.litFindMatchAt needle hay.toList k)) := by
  intro a S needle
  obtain ⟨hib, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    find_run_first_match hv hctx hrcx
  have hne : 1 ≤ needle.length := by
    have hlen : needle.length = (Spec.litFindReadU64Le ctx.toList).toNat :=
      Spec.litFindNeedle_length (by simp [hctx]) hN
    omega
  have hspec : Spec.litFindAbiSpec ctx.toList hay.toList (regs .rdx) =
      match Spec.firstMatchOption needle hay.toList with
      | some i => BitVec.ofNat 64 i
      | none => BitVec.ofInt 64 (-2) := by
    unfold Spec.litFindAbiSpec
    have hnot : ¬ (65536 < hay.size ∨ (Spec.litFindReadU64Le ctx.toList).toNat = 0 ∨
        64 < (Spec.litFindReadU64Le ctx.toList).toNat) := by omega
    simp [hop, hnot, needle]
    rfl
  rw [hspec] at hrax
  refine ⟨hib, u, insns, hexec, hinsns, ?_⟩
  rcases Spec.firstMatchIndex_spec needle hay.toList hne with ⟨hlt, hmatch, hmin⟩ | ⟨heq, hnone⟩
  · left
    have hlt' : Spec.firstMatchIndex needle hay.toList < hay.size := by simpa using hlt
    have hopt : Spec.firstMatchOption needle hay.toList = some (Spec.firstMatchIndex needle hay.toList) := by
      simp [Spec.firstMatchOption, hlt']
    rw [hopt] at hrax
    exact ⟨hlt', hrax, hmatch, hmin⟩
  · right
    have heq' : Spec.firstMatchIndex needle hay.toList = hay.size := by simpa using heq
    have hopt : Spec.firstMatchOption needle hay.toList = none := by
      simp [Spec.firstMatchOption, heq']
    rw [hopt] at hrax
    exact ⟨heq', hrax, hnone⟩

/-- Out-of-range needle (`nlen = 0` or `nlen > 64`) or haystack (`hay.size > 65536`) is
rejected fail-closed with `RAX = -1` (`0xffffffffffffffff#64`). -/
theorem find_run_rejects_out_of_range {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) (hop : regs .rdx = 1#64)
    (hbad : hay.size > 65536 ∨ (Spec.litFindReadU64Le ctx.toList).toNat < 1 ∨
      (Spec.litFindReadU64Le ctx.toList).toNat > 64) :
    let a := call regs stk ctx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound layout S ∧
      u.r .rax = BitVec.ofInt 64 (-1) := by
  intro a S
  obtain ⟨hib, u, insns, hexec, _, hinsns, _, _, hrax, _, _, _, _, _, _, _, _, _, _⟩ :=
    find_run_first_match hv hctx hrcx
  have hspec : Spec.litFindAbiSpec ctx.toList hay.toList (regs .rdx) = BitVec.ofInt 64 (-1) := by
    unfold Spec.litFindAbiSpec
    have hbad' : 65536 < hay.size ∨ (Spec.litFindReadU64Le ctx.toList).toNat = 0 ∨
        64 < (Spec.litFindReadU64Le ctx.toList).toNat := by omega
    simp [hop, hbad']
  exact ⟨hib, u, insns, hexec, hinsns, hrax.trans hspec⟩

end NobleSearch.LiteralFind
