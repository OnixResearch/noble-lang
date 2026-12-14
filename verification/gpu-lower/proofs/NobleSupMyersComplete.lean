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
/-- The 1,917-byte superoptimized image strictly binds to its raw bytes and refines
the shared source program under the lowering's hints. -/
theorem validated :
    validateBound layout (NobleNative.imageBytes layout.image) hints source 1000000 = true := by
  decide +kernel

/-- Both lowerings report the same source program. -/
theorem same_source : source = Reg.source := rfl

/-- The byte-levenshtein/v1 contract at this build's 160-byte frame (112 B locals + 48 B pushes). -/
def frameContract : Layout := ⟨[], 112, fun m => 2048 + 40 * m⟩

/-- Every valid call to superopt Myers obtains its strict image binding, final-memory
read-only preservation, and computable inclusive native-instruction upper bound
`insnBound layout (Reg.myersSourceBound a.m a.n)` directly from the ONE shared
source bound in `NobleRegMyersSrcComplete` — ZERO per-build bound proof here. -/
theorem valid_run {a : Call} (hv : valid frameContract a = true) :
    let rc := toCall (Reg.contract.space a.m) a
    let Smax := Reg.myersSourceBound a.m a.n
    NobleNative.ImageBound layout (NobleNative.imageBytes layout.image) = true ∧
    ∃ t insns,
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.runMachine layout rc f (NobleNative.entry rc) = some t) ∧
      insns ≤ NobleNative.insnBound layout Smax ∧
      Reg.restored a t = true ∧
      (t.r .rax).toNat = D a.x a.y ∧
      Optimal a.x a.y (t.r .rax).toNat ∧
      (∀ p o, NobleNative.locate rc.regions 0 p.toNat 1 = some (o, false) →
        NobleNative.callerVisibleMem rc t.heap p = NobleNative.callerVisibleMem rc rc.heap0 p) :=
  (Reg.distance_run (same_source ▸ validated) rfl (fun _ => rfl) hv).2

end NobleByteLev.Myers.Sup
