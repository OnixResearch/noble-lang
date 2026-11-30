/-!
# GPU-HW-28b: Mechanized Race-Freedom & Memory Safety for `RWKV-ASYNC-01`

This standalone Lean 4.35 proof formalizes Noble's linear async GPU launch
completion capability discipline (`RWKV-ASYNC-01` in
`tools/noble-stepper/src/rwkv_plane.rs`).

Main results (zero `sorry`, standard axioms only):
1. `step_preserves_safe`: every accepted `RWKV-ASYNC-01` operation
   (`allocBuf`, `launchAsync`, `awaitFence`, `hostRead`, `freeBuf`) preserves:
   - `NoConcurrentRaces`: no two distinct in-flight GPU fences can have a W-W or
     R-W data race on any buffer under arbitrary device completion orderings,
     and no single launch reads and writes the same buffer concurrently.
   - `NoUseAfterFree`: every buffer referenced by any in-flight GPU fence is
     guaranteed to remain live (`live b = true`).
2. `trace_preserves_safe`: any multi-step async schedule accepted from the empty
   initial state satisfies `NoConcurrentRaces ∧ NoUseAfterFree` at EVERY step.
3. `host_read_no_pending_write`: whenever `hostRead b` is accepted, no in-flight
   GPU kernel is concurrently writing `b`.
4. `free_no_inflight_access`: whenever `freeBuf b` is accepted, no in-flight GPU
   kernel is reading or writing `b`.
5. `clean_exit_sound`: when `CleanExit st` holds, every fence has been awaited
   and every allocated buffer has been freed.
-/

namespace NobleAsyncGpuRaceFreedom

/-- An async GPU kernel launch fence carrying its read inputs and write outputs. -/
structure Fence where
  id      : Nat
  inputs  : List Nat
  outputs : List Nat
  awaited : Bool

/-- Machine state for `RWKV-ASYNC-01`: live buffer predicate + fence table. -/
structure AsyncState where
  live   : Nat → Bool
  fences : List Fence

/-- Initial empty schedule state. -/
def initState : AsyncState where
  live   := fun _ => false
  fences := []

/-- A fence is currently in-flight if it belongs to `fences` and is not awaited. -/
def InFlight (fences : List Fence) (f : Fence) : Prop :=
  f ∈ fences ∧ f.awaited = false

/-- True iff some in-flight GPU fence reads buffer `b`. -/
def PendingRead (fences : List Fence) (b : Nat) : Prop :=
  ∃ f, InFlight fences f ∧ b ∈ f.inputs

/-- True iff some in-flight GPU fence writes buffer `b`. -/
def PendingWrite (fences : List Fence) (b : Nat) : Prop :=
  ∃ f, InFlight fences f ∧ b ∈ f.outputs

/-- All fence IDs in the table are unique (so `id` identifies a fence). -/
def FreshFenceId (fences : List Fence) (fid : Nat) : Prop :=
  ∀ f, f ∈ fences → f.id ≠ fid

/-- Unique IDs across the fence table. -/
def UniqueFenceIds (fences : List Fence) : Prop :=
  ∀ f1 f2, f1 ∈ fences → f2 ∈ fences → f1.id = f2.id → f1 = f2

/-- Mark fence `fid` as awaited in the fence table. -/
def markAwaited (fid : Nat) : List Fence → List Fence
  | []      => []
  | f :: fs =>
    if f.id = fid then { f with awaited := true } :: markAwaited fid fs
    else f :: markAwaited fid fs

/-- Update the `live` predicate at a single buffer ID. -/
def setLive (live : Nat → Bool) (b : Nat) (v : Bool) : Nat → Bool :=
  fun x => if x = b then v else live x

/-- No W-W or R-W races across any in-flight GPU kernels (arbitrary completion orders),
    plus no intra-launch R-W aliasing. -/
structure NoConcurrentRaces (fences : List Fence) : Prop where
  noIntraRW : ∀ f b, InFlight fences f → b ∈ f.inputs → b ∉ f.outputs
  noWW      : ∀ f1 f2 b, InFlight fences f1 → InFlight fences f2 →
                f1.id ≠ f2.id → b ∈ f1.outputs → b ∉ f2.outputs
  noRW      : ∀ f1 f2 b, InFlight fences f1 → InFlight fences f2 →
                f1.id ≠ f2.id → b ∈ f1.inputs → b ∉ f2.outputs

/-- Every buffer read or written by any in-flight GPU fence is still live. -/
def NoUseAfterFree (live : Nat → Bool) (fences : List Fence) : Prop :=
  ∀ f b, InFlight fences f → (b ∈ f.inputs ∨ b ∈ f.outputs) → live b = true

/-- Combined global invariant preserved by `RWKV-ASYNC-01`. -/
structure SafeAsync (st : AsyncState) : Prop where
  uniqueIds : UniqueFenceIds st.fences
  raceFree  : NoConcurrentRaces st.fences
  noUaf     : NoUseAfterFree st.live st.fences

/-- Operations in the `RWKV-ASYNC-01` linear async GPU plan grammar. -/
inductive AsyncOp where
  | allocBuf (b : Nat)
  | launchAsync (fid : Nat) (ins outs : List Nat)
  | awaitFence (fid : Nat)
  | hostRead (b : Nat)
  | freeBuf (b : Nat)

/-- Accepted transition relation mirroring `tools/noble-stepper/src/rwkv_plane.rs`. -/
inductive AsyncStep : AsyncOp → AsyncState → AsyncState → Prop where
  | allocBuf {st : AsyncState} {b : Nat}
      (hFresh : st.live b = false) :
      AsyncStep (.allocBuf b) st ⟨setLive st.live b true, st.fences⟩

  | launchAsync {st : AsyncState} {fid : Nat} {ins outs : List Nat}
      (hFidFresh : FreshFenceId st.fences fid)
      (hInsLive  : ∀ b, b ∈ ins → st.live b = true)
      (hOutsLive : ∀ b, b ∈ outs → st.live b = true)
      (hIntraDisj : ∀ b, b ∈ ins → b ∉ outs)
      (hInsNoWrite : ∀ b, b ∈ ins → ¬ PendingWrite st.fences b)
      (hOutsNoRead : ∀ b, b ∈ outs → ¬ PendingRead st.fences b)
      (hOutsNoWrite : ∀ b, b ∈ outs → ¬ PendingWrite st.fences b) :
      AsyncStep (.launchAsync fid ins outs) st
        ⟨st.live, ⟨fid, ins, outs, false⟩ :: st.fences⟩

  | awaitFence {st : AsyncState} {fid : Nat}
      (hExists : ∃ f, InFlight st.fences f ∧ f.id = fid) :
      AsyncStep (.awaitFence fid) st ⟨st.live, markAwaited fid st.fences⟩

  | hostRead {st : AsyncState} {b : Nat}
      (hLive : st.live b = true)
      (hNoPendingWrite : ¬ PendingWrite st.fences b) :
      AsyncStep (.hostRead b) st st

  | freeBuf {st : AsyncState} {b : Nat}
      (hLive : st.live b = true)
      (hNoPendingRead : ¬ PendingRead st.fences b)
      (hNoPendingWrite : ¬ PendingWrite st.fences b) :
      AsyncStep (.freeBuf b) st ⟨setLive st.live b false, st.fences⟩

/-- Multi-step execution of an `RWKV-ASYNC-01` plan trace. -/
inductive AsyncTrace : List AsyncOp → AsyncState → AsyncState → Prop where
  | nil {st : AsyncState} :
      AsyncTrace [] st st
  | cons {op : AsyncOp} {ops : List AsyncOp} {st1 st2 st3 : AsyncState} :
      AsyncStep op st1 st2 → AsyncTrace ops st2 st3 → AsyncTrace (op :: ops) st1 st3

/-- Clean terminal state checked at `RWKV-ASYNC-01` plan finish. -/
structure CleanExit (st : AsyncState) : Prop where
  allAwaited : ∀ f, f ∈ st.fences → f.awaited = true
  allFreed   : ∀ b, st.live b = false

private theorem mem_markAwaited {fid : Nat} {fs : List Fence} {f : Fence}
    (h : f ∈ markAwaited fid fs) :
    ∃ g, g ∈ fs ∧
      ((g.id = fid ∧ f = { g with awaited := true }) ∨ (g.id ≠ fid ∧ f = g)) := by
  induction fs with
  | nil => cases h
  | cons x xs ih =>
    simp only [markAwaited] at h
    split at h
    · rename_i hx
      cases h with
      | head => exact ⟨x, List.Mem.head _, Or.inl ⟨hx, rfl⟩⟩
      | tail _ htail =>
        rcases ih htail with ⟨g, hg, hcase⟩
        exact ⟨g, List.Mem.tail _ hg, hcase⟩
    · rename_i hx
      cases h with
      | head => exact ⟨f, List.Mem.head _, Or.inr ⟨hx, rfl⟩⟩
      | tail _ htail =>
        rcases ih htail with ⟨g, hg, hcase⟩
        exact ⟨g, List.Mem.tail _ hg, hcase⟩

private theorem inflight_markAwaited {fid : Nat} {fs : List Fence} {f : Fence}
    (h : InFlight (markAwaited fid fs) f) :
    InFlight fs f := by
  rcases h with ⟨hmem, haw⟩
  rcases mem_markAwaited hmem with ⟨g, hg, hcase⟩
  rcases hcase with ⟨_, hfEq⟩ | ⟨_, hfEq⟩
  · subst hfEq
    cases haw
  · subst hfEq
    exact ⟨hg, haw⟩

private theorem uniqueIds_markAwaited {fid : Nat} {fs : List Fence}
    (hU : UniqueFenceIds fs) :
    UniqueFenceIds (markAwaited fid fs) := by
  intro f1 f2 h1 h2 hId
  rcases mem_markAwaited h1 with ⟨g1, hg1, hcase1⟩
  rcases mem_markAwaited h2 with ⟨g2, hg2, hcase2⟩
  rcases hcase1 with ⟨hid1, hf1⟩ | ⟨hneq1, hf1⟩
  · rcases hcase2 with ⟨hid2, hf2⟩ | ⟨hneq2, hf2⟩
    · subst hf1; subst hf2
      have hgEq : g1 = g2 := hU g1 g2 hg1 hg2 (by simpa using hId)
      subst hgEq
      rfl
    · subst hf1; subst hf2
      exact False.elim (hneq2 (hId.symm.trans hid1))
  · rcases hcase2 with ⟨hid2, hf2⟩ | ⟨hneq2, hf2⟩
    · subst hf1; subst hf2
      exact False.elim (hneq1 (hId.trans hid2))
    · rw [hf1, hf2]
      exact hU g1 g2 hg1 hg2 (by rw [← hf1, ← hf2]; exact hId)

/-- Base case: the empty initial state satisfies `SafeAsync`. -/
theorem initState_safe : SafeAsync initState := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f1 _ h1; cases h1
  · intro f _ h; cases h.1
  · intro f1 _ _ h; cases h.1
  · intro f1 _ _ h; cases h.1
  · intro f _ h; cases h.1

/-- Theorem 1: Every valid `RWKV-ASYNC-01` step preserves `SafeAsync`
    (`UniqueFenceIds`, `NoConcurrentRaces`, and `NoUseAfterFree`). -/
theorem step_preserves_safe
    {op : AsyncOp} {st1 st2 : AsyncState}
    (hStep : AsyncStep op st1 st2)
    (hSafe : SafeAsync st1) :
    SafeAsync st2 := by
  rcases hSafe with ⟨hUniq, hRace, hNoUaf⟩
  cases hStep with
  | @allocBuf _ b hFresh =>
    refine ⟨hUniq, hRace, ?_⟩
    intro f x hIn hAcc
    have hLiveOld : st1.live x = true := hNoUaf f x hIn hAcc
    unfold setLive
    by_cases hxb : x = b
    · simp [hxb]
    · simp [hxb, hLiveOld]

  | @launchAsync _ fid ins outs hFidFresh hInsLive hOutsLive hIntraDisj
      hInsNoWrite hOutsNoRead hOutsNoWrite =>
    let fNew : Fence := ⟨fid, ins, outs, false⟩
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- UniqueFenceIds
      intro f1 f2 h1 h2 hId
      cases h1 with
      | head =>
        cases h2 with
        | head => rfl
        | tail _ h2Old =>
          exact False.elim (hFidFresh f2 h2Old hId.symm)
      | tail _ h1Old =>
        cases h2 with
        | head =>
          exact False.elim (hFidFresh f1 h1Old hId)
        | tail _ h2Old =>
          exact hUniq f1 f2 h1Old h2Old hId
    · -- noIntraRW
      intro f b hIn hBIn
      rcases hIn with ⟨hmem, haw⟩
      cases hmem with
      | head => exact hIntraDisj b hBIn
      | tail _ hOld => exact hRace.noIntraRW f b ⟨hOld, haw⟩ hBIn
    · -- noWW
      intro f1 f2 b hIn1 hIn2 hNeq hOut1 hOut2
      rcases hIn1 with ⟨hmem1, haw1⟩
      rcases hIn2 with ⟨hmem2, haw2⟩
      cases hmem1 with
      | head =>
        cases hmem2 with
        | head => exact hNeq rfl
        | tail _ h2Old =>
          exact hOutsNoWrite b hOut1 ⟨f2, ⟨h2Old, haw2⟩, hOut2⟩
      | tail _ h1Old =>
        cases hmem2 with
        | head =>
          exact hOutsNoWrite b hOut2 ⟨f1, ⟨h1Old, haw1⟩, hOut1⟩
        | tail _ h2Old =>
          exact hRace.noWW f1 f2 b ⟨h1Old, haw1⟩ ⟨h2Old, haw2⟩ hNeq hOut1 hOut2
    · -- noRW
      intro f1 f2 b hIn1 hIn2 hNeq hInB hOutB
      rcases hIn1 with ⟨hmem1, haw1⟩
      rcases hIn2 with ⟨hmem2, haw2⟩
      cases hmem1 with
      | head =>
        cases hmem2 with
        | head => exact hNeq rfl
        | tail _ h2Old =>
          exact hInsNoWrite b hInB ⟨f2, ⟨h2Old, haw2⟩, hOutB⟩
      | tail _ h1Old =>
        cases hmem2 with
        | head =>
          exact hOutsNoRead b hOutB ⟨f1, ⟨h1Old, haw1⟩, hInB⟩
        | tail _ h2Old =>
          exact hRace.noRW f1 f2 b ⟨h1Old, haw1⟩ ⟨h2Old, haw2⟩ hNeq hInB hOutB
    · -- NoUseAfterFree
      intro f b hIn hAcc
      rcases hIn with ⟨hmem, haw⟩
      cases hmem with
      | head =>
        rcases hAcc with hBIn | hBOut
        · exact hInsLive b hBIn
        · exact hOutsLive b hBOut
      | tail _ hOld =>
        exact hNoUaf f b ⟨hOld, haw⟩ hAcc

  | @awaitFence _ fid hExists =>
    refine ⟨uniqueIds_markAwaited hUniq, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro f b hIn hBIn
      exact hRace.noIntraRW f b (inflight_markAwaited hIn) hBIn
    · intro f1 f2 b hIn1 hIn2 hNeq hOut1
      exact hRace.noWW f1 f2 b (inflight_markAwaited hIn1) (inflight_markAwaited hIn2) hNeq hOut1
    · intro f1 f2 b hIn1 hIn2 hNeq hInB
      exact hRace.noRW f1 f2 b (inflight_markAwaited hIn1) (inflight_markAwaited hIn2) hNeq hInB
    · intro f b hIn hAcc
      exact hNoUaf f b (inflight_markAwaited hIn) hAcc

  | hostRead _ _ =>
    exact ⟨hUniq, hRace, hNoUaf⟩

  | @freeBuf _ b hLive hNoRead hNoWrite =>
    refine ⟨hUniq, hRace, ?_⟩
    intro f x hIn hAcc
    have hNeq : x ≠ b := by
      intro hEq
      subst hEq
      rcases hAcc with hBIn | hBOut
      · exact hNoRead ⟨f, hIn, hBIn⟩
      · exact hNoWrite ⟨f, hIn, hBOut⟩
    unfold setLive
    simp [hNeq]
    exact hNoUaf f x hIn hAcc

/-- Theorem 2: Any multi-step `RWKV-ASYNC-01` trace from `initState` is guaranteed
    race-free and UAF-free at every reachable state. -/
theorem trace_preserves_safe
    {ops : List AsyncOp} {st1 st2 : AsyncState}
    (hTrace : AsyncTrace ops st1 st2)
    (hSafe : SafeAsync st1) :
    SafeAsync st2 := by
  induction hTrace with
  | nil => exact hSafe
  | cons hStep _ ih =>
    exact ih (step_preserves_safe hStep hSafe)

theorem valid_plan_race_and_uaf_free
    {ops : List AsyncOp} {stFinal : AsyncState}
    (hTrace : AsyncTrace ops initState stFinal) :
    NoConcurrentRaces stFinal.fences ∧ NoUseAfterFree stFinal.live stFinal.fences := by
  have hSafe := trace_preserves_safe hTrace initState_safe
  exact ⟨hSafe.raceFree, hSafe.noUaf⟩

/-- Theorem 3: At any accepted `hostRead b`, no in-flight GPU kernel writes `b`. -/
theorem host_read_no_pending_write
    {b : Nat} {st1 st2 : AsyncState}
    (hStep : AsyncStep (.hostRead b) st1 st2) :
    ∀ f, InFlight st1.fences f → b ∉ f.outputs := by
  cases hStep with
  | hostRead _ hNoWrite =>
    intro f hIn hOut
    exact hNoWrite ⟨f, hIn, hOut⟩

/-- Theorem 4: At any accepted `freeBuf b`, no in-flight GPU kernel reads or writes `b`. -/
theorem free_no_inflight_access
    {b : Nat} {st1 st2 : AsyncState}
    (hStep : AsyncStep (.freeBuf b) st1 st2) :
    ∀ f, InFlight st1.fences f → b ∉ f.inputs ∧ b ∉ f.outputs := by
  cases hStep with
  | freeBuf _ hNoRead hNoWrite =>
    intro f hIn
    exact ⟨fun hInB => hNoRead ⟨f, hIn, hInB⟩, fun hOutB => hNoWrite ⟨f, hIn, hOutB⟩⟩

/-- Theorem 5: A clean exit leaves zero in-flight GPU fences and zero leaked live buffers. -/
theorem clean_exit_sound {st : AsyncState} (hClean : CleanExit st) :
    (∀ f, ¬ InFlight st.fences f) ∧ (∀ b, st.live b = false) := by
  refine ⟨?_, hClean.allFreed⟩
  intro f ⟨hmem, haw⟩
  have hTrue := hClean.allAwaited f hmem
  rw [hTrue] at haw
  cases haw

#print axioms initState_safe
#print axioms step_preserves_safe
#print axioms trace_preserves_safe
#print axioms valid_plan_race_and_uaf_free
#print axioms host_read_no_pending_write
#print axioms free_no_inflight_access
#print axioms clean_exit_sound

end NobleAsyncGpuRaceFreedom
