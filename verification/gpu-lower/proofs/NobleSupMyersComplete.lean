import NobleRegMyersComplete
import NobleSupMyersSource

/-!
The superoptimized build of the Myers kernel (`compile-store-world-superopt`,
the 1,917-byte image of `NobleMyersComplete`) by translation validation. The
same validator accepts it against the superopt lowering's location report;
that report carries the same source program as the regalloc lowering's
(`same_source`), so the regalloc source proof applies unchanged and
`NobleRegMyersComplete.distance_run` gives the theorem.

`NobleMyersComplete` proves the same image fragment by fragment over
`NobleNativeMachine`, with a closed-form fuel bound and the final program
counter; this theorem states only that some fuel suffices.
-/
set_option autoImplicit false
namespace NobleByteLev.Myers.Sup
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleNative.Refine
open NobleByteLev.Myers NobleByteLev

set_option maxRecDepth 100000 in
/-- The image refines the source program under the lowering's hints. -/
theorem validated : validate layout (NobleNative.program layout) hints source 1000000 = true := by
  decide +kernel

/-- Both lowerings report the same source program. -/
theorem same_source : source = Reg.source := rfl

/-- The byte-levenshtein/v1 contract at this build's 160-byte frame. -/
def frameContract : Layout := ⟨[], 112, fun m => 2048 + 40 * m⟩

/-- Every valid call returns the edit distance, restoring the callee-saved registers and the
stack pointer, and the result is optimal. -/
theorem valid_run {a : Call} (hv : valid frameContract a = true) :
    ∃ N t, (∀ f, N ≤ f → NobleNative.runMachine layout (toCall (Reg.contract.space a.m) a) f
        (NobleNative.entry (toCall (Reg.contract.space a.m) a)) = some t) ∧
      Reg.restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat :=
  Reg.distance_run (same_source ▸ validated) rfl (fun _ => rfl) hv

end NobleByteLev.Myers.Sup
