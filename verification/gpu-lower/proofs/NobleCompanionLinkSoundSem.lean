import X86_64StoreWorldSem

/-!
# Linked StoreWorld Companion Soundness & Empty-Link Refutation (`NobleCompanionLinkSoundSem`)

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`) addressing Audit Finding `[P0-2]`:

1. **Constructive Refutation (`neg_empty_link_companion_unsound`)**:
   - Proves why checking `CompanionProgEq` under an **empty** link table (`linkTable = []`)
     is UNSOUND for linked `StoreWorldProg`s containing `.call` / `.callSW`:
     under `linkTable = []`, `evalStoreWorldStmt [] (.call dst idx h args)` silently becomes a
     no-op `(env, w)` because `[][idx]? = none`, while `evalSWStmtStepBound [] (.call ... []) = 2`
     matches `.copy 0 0`!
   - Exhibits two concrete `StoreWorldProg`s (`p_with_call`, `p_dropped_call`) and a non-empty
     `companionLinkTable` such that:
     - `∀ a0 a1 a2 a3 mem, evalStoreWorldProg p_with_call [] a0 a1 a2 a3 mem = evalStoreWorldProg p_dropped_call [] a0 a1 a2 a3 mem`
     - `∀ init, swStepBound p_with_call [] init = swStepBound p_dropped_call [] init`
     - `∀ init, swInclusiveStepBound p_with_call [] init = swInclusiveStepBound p_dropped_call [] init`
     YET under the real non-empty `companionLinkTable`:
     - `∀ a0 a1 a2 a3 mem, evalStoreWorldProg p_with_call companionLinkTable a0 a1 a2 a3 mem ≠ evalStoreWorldProg p_dropped_call companionLinkTable a0 a1 a2 a3 mem`
     - `∀ init, swInclusiveStepBound p_with_call companionLinkTable init ≠ swInclusiveStepBound p_dropped_call companionLinkTable init`!
2. **Positive Meta-Theorem (`linked_companion_eq_preserves_refinement`)**:
   - Proves that when two `StoreWorldProg`s agree on `evalStoreWorldProg _ links`,
     `swStepBound _ links`, AND `swInclusiveStepBound _ links` under the **same** concrete
     `links := callees.map LinkedCallee.toLinkEntry` (plus `swStaticStackBound prog1 links ≤ swStaticStackBound prog2 links`),
     concrete linked-binary refinement (`ExecStoreWorldLinkedWithRes`, return value, final memory,
     frame preservation, callee-saved registers, caller step bound, inclusive step bound, and
     static stack bound) transfers cleanly from `prog1` to `prog2`!
   - Also provides `linked_companion_eq_transfers_validated_inclusive` transferring
     `validateStoreWorldLinked_inclusive_sound` directly across `LinkedCompanionProgEq`.
-/

set_option autoImplicit false

namespace NobleCompanionLinkSoundSem

open NobleMemSem (Mem MemRange memFramePreserved)
open X86_64MemSem (MemAbiInitState)
open X86_64CallLinkSem (CalleeContract LinkEntry CalleeFramePreserving StackMemDisjoint
  CallLinkState CallerSavedHavoc initCallLinkState linkTableWellFormed
  LinkedCallee LinkedImageLayout CalleeResourceSound)
open X86_64StoreWorldSem (StoreWorldStmt StoreWorldProg
  SWProgSafe evalStoreWorldProg swStepBound swInclusiveStepBound
  swStaticStackBound ExecStoreWorldLinkedWithRes validateStoreWorldLinked
  validateStoreWorldLinked_inclusive_sound)

/-! ============================================================================
    SECTION 1: Constructive Refutation of Empty-Link `CompanionProgEq` (`[P0-2]`)
    ============================================================================ -/

/-- Concrete `CalleeContract` returning constant `1#64` with read-only memory and 5-step budget. -/
def companionConstOneContract : CalleeContract where
  fnHash := "companion-link-sound-const-one/v1"
  arity := 0
  precond := fun _ _ _ _ _ _ _ => True
  specRet := fun _ _ _ _ _ => 1#64
  specMem := fun _ _ _ _ mem => mem
  calleeStackBytes := 16
  calleeFuel := fun _ => 5
  arity_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, rfl, rfl⟩
  readOnly := true
  readOnly_sound := fun _ _ _ _ _ _ => rfl
  calleeStepBound := fun _ _ _ _ _ => 5
  calleeStepBound_arity_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- Non-empty `LinkEntry` table binding callee index `0` to `companionConstOneContract`. -/
def companionLinkTable : List LinkEntry :=
  [ { targetOff := 64, contract := companionConstOneContract } ]

/-- Concrete `StoreWorldProg` that sets slot `0` to `0#64` and then calls callee `0`
    (`companionConstOneContract`) into slot `0`. Under `linkTable = []`, the `.call`
    silently reduces to a no-op returning `0#64`; under `companionLinkTable`, it returns `1#64`. -/
def p_with_call : StoreWorldProg where
  numSlots      := 4
  frameBytes    := 32
  body          := .pair (.setConst 0 0#64) (.call 0 0 "companion-link-sound-const-one/v1" [])
  retSlot       := 0
  requiresWorld := true

/-- Concrete `StoreWorldProg` with the call DROPPED and replaced by `.copy 0 0` (matching exact
    caller step count `2` of `.call _ _ _ []`). Returns `0#64` under EVERY link table! -/
def p_dropped_call : StoreWorldProg where
  numSlots      := 4
  frameBytes    := 32
  body          := .pair (.setConst 0 0#64) (.copy 0 0)
  retSlot       := 0
  requiresWorld := true

private theorem eval_p_with_call_empty (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    evalStoreWorldProg p_with_call [] a0 a1 a2 a3 mem = (0#64, mem) := by
  rfl

private theorem eval_p_dropped_call_empty (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    evalStoreWorldProg p_dropped_call [] a0 a1 a2 a3 mem = (0#64, mem) := by
  rfl

private theorem eval_p_with_call_linked (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    evalStoreWorldProg p_with_call companionLinkTable a0 a1 a2 a3 mem = (1#64, mem) := by
  rfl

private theorem eval_p_dropped_call_linked (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    evalStoreWorldProg p_dropped_call companionLinkTable a0 a1 a2 a3 mem = (0#64, mem) := by
  rfl

private theorem stepBound_p_with_call_empty (init : MemAbiInitState) :
    swStepBound p_with_call [] init = 14 := rfl

private theorem stepBound_p_dropped_call_empty (init : MemAbiInitState) :
    swStepBound p_dropped_call [] init = 14 := rfl

private theorem inclStepBound_p_with_call_empty (init : MemAbiInitState) :
    swInclusiveStepBound p_with_call [] init = 14 := rfl

private theorem inclStepBound_p_dropped_call_empty (init : MemAbiInitState) :
    swInclusiveStepBound p_dropped_call [] init = 14 := rfl

private theorem inclStepBound_p_with_call_linked (init : MemAbiInitState) :
    swInclusiveStepBound p_with_call companionLinkTable init = 19 := rfl

private theorem inclStepBound_p_dropped_call_linked (init : MemAbiInitState) :
    swInclusiveStepBound p_dropped_call companionLinkTable init = 14 := rfl

/-- **Constructive Refutation (`neg_empty_link_companion_unsound`, `[P0-2]`):**
    Exhibits `p_with_call`, `p_dropped_call`, and non-empty `companionLinkTable` such that:
    1. Under the empty link table `[]`, BOTH programs have IDENTICAL `evalStoreWorldProg`
       on ALL inputs `(a0, a1, a2, a3, mem)`, IDENTICAL `swStepBound` on ALL `init`, AND
       IDENTICAL `swInclusiveStepBound` on ALL `init`;
    2. YET under the real non-empty `companionLinkTable`, `evalStoreWorldProg` DIVERGES
       on EVERY input (`(1#64, mem) ≠ (0#64, mem)`) AND `swInclusiveStepBound` DIVERGES
       on EVERY `init` (`19 ≠ 14`)!

    Therefore, verifying companion equivalence under `linkTable = []` is strictly UNSOUND
    whenever a `StoreWorldProg` links external callees. -/
theorem neg_empty_link_companion_unsound :
    companionLinkTable ≠ [] ∧
    (∀ (a0 a1 a2 a3 : BitVec 64) (mem : Mem),
      evalStoreWorldProg p_with_call [] a0 a1 a2 a3 mem =
      evalStoreWorldProg p_dropped_call [] a0 a1 a2 a3 mem) ∧
    (∀ (init : MemAbiInitState),
      swStepBound p_with_call [] init = swStepBound p_dropped_call [] init) ∧
    (∀ (init : MemAbiInitState),
      swInclusiveStepBound p_with_call [] init = swInclusiveStepBound p_dropped_call [] init) ∧
    (∀ (a0 a1 a2 a3 : BitVec 64) (mem : Mem),
      evalStoreWorldProg p_with_call companionLinkTable a0 a1 a2 a3 mem ≠
      evalStoreWorldProg p_dropped_call companionLinkTable a0 a1 a2 a3 mem) ∧
    (∀ (init : MemAbiInitState),
      swInclusiveStepBound p_with_call companionLinkTable init ≠
      swInclusiveStepBound p_dropped_call companionLinkTable init) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 mem
    rw [eval_p_with_call_empty, eval_p_dropped_call_empty]
  · intro init
    rw [stepBound_p_with_call_empty, stepBound_p_dropped_call_empty]
  · intro init
    rw [inclStepBound_p_with_call_empty, inclStepBound_p_dropped_call_empty]
  · intro a0 a1 a2 a3 mem heq
    rw [eval_p_with_call_linked, eval_p_dropped_call_linked] at heq
    have hfst : (1#64 : BitVec 64) = 0#64 := congrArg Prod.fst heq
    exact (by decide : (1#64 : BitVec 64) ≠ 0#64) hfst
  · intro init heq
    rw [inclStepBound_p_with_call_linked, inclStepBound_p_dropped_call_linked] at heq
    omega

/-! ============================================================================
    SECTION 2: Positive Meta-Theorem — Same-`links` Companion Equivalence
               Preserves Full Linked-Binary Refinement (`[P0-2]`)
    ============================================================================ -/

/-- Exact companion semantic & resource agreement between two `StoreWorldProg`s evaluated
    under the **same** concrete `links : List LinkEntry`. -/
structure LinkedCompanionProgEq (prog1 prog2 : StoreWorldProg) (links : List LinkEntry) : Prop where
  eval_eq :
    ∀ (a0 a1 a2 a3 : BitVec 64) (mem : Mem),
      evalStoreWorldProg prog1 links a0 a1 a2 a3 mem =
      evalStoreWorldProg prog2 links a0 a1 a2 a3 mem
  step_bound_eq :
    ∀ (init : MemAbiInitState),
      swStepBound prog1 links init = swStepBound prog2 links init
  inclusive_step_bound_eq :
    ∀ (init : MemAbiInitState),
      swInclusiveStepBound prog1 links init = swInclusiveStepBound prog2 links init

/-- **Positive Meta-Theorem (`linked_companion_eq_preserves_refinement`, `[P0-2]`):**
    Whenever `prog1` and `prog2` agree on `evalStoreWorldProg _ links`, `swStepBound _ links`,
    and `swInclusiveStepBound _ links` under the **same** `links := callees.map LinkedCallee.toLinkEntry`
    (with `swStaticStackBound prog1 links ≤ swStaticStackBound prog2 links`), any concrete
    linked-binary inclusive refinement witness (`ExecStoreWorldLinkedWithRes`) for `prog1`
    transfers cleanly to `prog2` with exact preservation of return value, final memory,
    frame preservation, callee-saved registers, caller step bound, inclusive step bound,
    and static stack envelope! -/
theorem linked_companion_eq_preserves_refinement
    (prog1 prog2 : StoreWorldProg)
    (callees : List LinkedCallee)
    (linkedImage : List UInt8)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc)
    (hEval : ∀ (a0 a1 a2 a3 : BitVec 64) (mem : Mem),
      evalStoreWorldProg prog1 (callees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem =
      evalStoreWorldProg prog2 (callees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem)
    (hStep : ∀ (stInit : MemAbiInitState),
      swStepBound prog1 (callees.map LinkedCallee.toLinkEntry) stInit =
      swStepBound prog2 (callees.map LinkedCallee.toLinkEntry) stInit)
    (hIncl : ∀ (stInit : MemAbiInitState),
      swInclusiveStepBound prog1 (callees.map LinkedCallee.toLinkEntry) stInit =
      swInclusiveStepBound prog2 (callees.map LinkedCallee.toLinkEntry) stInit)
    (hStackLe :
      swStaticStackBound prog1 (callees.map LinkedCallee.toLinkEntry) ≤
      swStaticStackBound prog2 (callees.map LinkedCallee.toLinkEntry))
    (hRef1 :
      let links := callees.map LinkedCallee.toLinkEntry
      let spec1 := evalStoreWorldProg prog1 links init.rdi init.rsi init.rdx init.rcx init.mem0
      ∃ (steps totalSteps : Nat) (post : CallLinkState),
        ExecStoreWorldLinkedWithRes linkedImage callees havoc steps totalSteps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound prog1 links init ∧
        totalSteps ≤ swInclusiveStepBound prog1 links init ∧
        post.halted = true ∧
        post.rax = spec1.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec1.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧
        post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧
        post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧
        post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧
        post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ swStaticStackBound prog1 links) :
    let links := callees.map LinkedCallee.toLinkEntry
    let spec2 := evalStoreWorldProg prog2 links init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes linkedImage callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog2 links init ∧
      totalSteps ≤ swInclusiveStepBound prog2 links init ∧
      post.halted = true ∧
      post.rax = spec2.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec2.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog2 links := by
  dsimp only at hRef1 ⊢
  rcases hRef1 with
    ⟨steps, totalSteps, post, hex, hsteps1, hincl1, hhalt, hrax1, hmem1, hframe,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax1⟩
  have hSpecEq := hEval init.rdi init.rsi init.rdx init.rcx init.mem0
  have hStepEq := hStep init
  have hInclEq := hIncl init
  refine ⟨steps, totalSteps, post, hex, ?_, ?_, hhalt, ?_, ?_, hframe,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, Nat.le_trans hmax1 hStackLe⟩
  · rw [← hStepEq]; exact hsteps1
  · rw [← hInclEq]; exact hincl1
  · rw [hrax1, hSpecEq]
  · intro addr; rw [hmem1 addr, hSpecEq]

/-- Direct corollary transferring `validateStoreWorldLinked_inclusive_sound` across
    `LinkedCompanionProgEq prog1 prog2 links` under the same `callees`. -/
theorem linked_companion_eq_transfers_validated_inclusive
    (prog1 prog2 : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hComp : LinkedCompanionProgEq prog1 prog2 (callees.map LinkedCallee.toLinkEntry))
    (hStackLe :
      swStaticStackBound prog1 (callees.map LinkedCallee.toLinkEntry) ≤
      swStaticStackBound prog2 (callees.map LinkedCallee.toLinkEntry))
    (hval : validateStoreWorldLinked prog1 callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog1 (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : SWProgSafe prog1 (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let links := callees.map LinkedCallee.toLinkEntry
    let spec2 := evalStoreWorldProg prog2 links init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes linkedImageChunks.flatten callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog2 links init ∧
      totalSteps ≤ swInclusiveStepBound prog2 links init ∧
      post.halted = true ∧
      post.rax = spec2.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec2.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog2 links := by
  dsimp only
  intro havoc
  exact linked_companion_eq_preserves_refinement prog1 prog2 callees linkedImageChunks.flatten
    init writable stackLimit stackMem0 havoc
    hComp.eval_eq hComp.step_bound_eq hComp.inclusive_step_bound_eq hStackLe
    (validateStoreWorldLinked_inclusive_sound prog1 callees callerChunks linkedImageChunks
      hval hframes hres init writable stackLimit stackMem0 halign hstack hdisj hsafe havoc)

/-- Positive non-vacuity check: `p_with_call` satisfies `LinkedCompanionProgEq` with a
    structurally reshaped companion (with trailing `.nop`) under `companionLinkTable`, whereas
    `p_dropped_call` is strictly refuted under `companionLinkTable`! -/
def p_with_call_reshaped : StoreWorldProg where
  numSlots      := 4
  frameBytes    := 32
  body          := .pair (.pair (.setConst 0 0#64) (.call 0 0 "companion-link-sound-const-one/v1" [])) .nop
  retSlot       := 0
  requiresWorld := true

theorem linked_companion_eq_nonvacuous :
    LinkedCompanionProgEq p_with_call p_with_call_reshaped companionLinkTable ∧
    ¬ LinkedCompanionProgEq p_with_call p_dropped_call companionLinkTable := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a0 a1 a2 a3 mem; rfl
  · intro init; rfl
  · intro init; rfl
  · intro hBad
    have hNe := neg_empty_link_companion_unsound.2.2.2.2.1 0#64 0#64 0#64 0#64 (fun _ => 0)
    exact hNe (hBad.eval_eq 0#64 0#64 0#64 0#64 (fun _ => 0))

end NobleCompanionLinkSoundSem

#print axioms NobleCompanionLinkSoundSem.neg_empty_link_companion_unsound
#print axioms NobleCompanionLinkSoundSem.linked_companion_eq_preserves_refinement
#print axioms NobleCompanionLinkSoundSem.linked_companion_eq_transfers_validated_inclusive
#print axioms NobleCompanionLinkSoundSem.linked_companion_eq_nonvacuous
