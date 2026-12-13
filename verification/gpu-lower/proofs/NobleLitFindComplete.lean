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
/-- The image refines the source program under the lowering's hints. -/
theorem validated : validate layout (program layout) hints source 1000000 = true := by
  decide +kernel

/-- Every call the region machine accepts, whose source run stays inside the
call's regions, returns the source program's result with the frame restored. -/
theorem refines {a : Call} (hv : valid layout a = true)
    (hok : (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true) :
    ∃ N u, (∀ f, N ≤ f → runMachine layout a f (entry a) = some u) ∧
      Returned a (NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
        (a.regs .rdx) (a.regs .rcx) (memOf a)).1 u :=
  validate_run validated rfl hv (memOf_callMem hv) hok

/-- Every literal_find call with a 72-byte context and the haystack length in `rcx`, in regions
the machine accepts, returns the source program's result with the frame restored. -/
theorem find_run {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    ∃ N u, (∀ f, N ≤ f →
        runMachine layout (call regs stk ctx hay) f (entry (call regs stk ctx hay)) = some u) ∧
      Returned (call regs stk ctx hay) (NobleBoundedBreakSem.evalSWBreakProg source [] (regs .rdi)
        (regs .rsi) (regs .rdx) (regs .rcx) (memOf (call regs stk ctx hay))).1 u :=
  refines hv (safe hv hctx hrcx)

end NobleSearch.LiteralFind
