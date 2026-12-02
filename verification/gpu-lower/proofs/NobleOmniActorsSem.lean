/-!
# Noble Theories #4 + #6 + Interaction-Net Bridge (`NobleOmniActorsSem`)

Standalone pure Lean 4.35 formalization (zero external imports, zero `sorry`,
strictly `["propext", "Classical.choice", "Quot.sound"]` axioms, passing
`nanoda_bin` under strict 8 MB stack and `leanchecker-paranoid --fresh`) covering:

1. **Omnisemantics over Finite Observable Event Traces (Theory #4A):**
   - `IoEvent` (`dmaFetch`, `dmaPublish`, `fence`, `hostReq`, `hostResp`,
     `actorSend`, `actorRecv`)
   - `omniExec (prog : EventProg) (s : State) (Q : State → List IoEvent → Prop) : Prop`
     universally quantifying external/device/host reads over ALL admissible replies
     (fixing forward simulation under nondeterministic devices/hosts without
     coinductive ITrees)
   - Compositional rules: `omni_conseq`, `omni_seq`, `omni_if`, `omni_loop`
   - Adequacy & forward refinement: `omni_sound_for_concrete`,
     `omni_refinement_sound`, `omni_refinement_seq`, `omni_refinement_if`,
     `omni_refinement_extRead`

2. **Unified Linear Typestate Tokens (Theory #4B — DMA + Host I/O):**
   - Generic finite `TokenLedger` multiset conservation (`token_ledger_conservation`)
   - **VirtIO DMA Descriptors** (`Free → Avail → Used(len, fetched) → Free`):
     `dma_token_conservation`, `dma_trace_conservation`, and single-fetch copy-out
     enforcement (`double_fetch_disallowed`)
   - **General-Purpose Host I/O Handles** (`Closed → Open → PendingIO → Ready → Closed`)
     with explicit cancellation accounting (`completed + cancelled + pending = submitted`):
     `host_handle_lifecycle_sound`, `host_trace_lifecycle_sound`, and
     fail-closed `use_after_close_refuted`

3. **Total `step(State, Event)` Reactive Services (Theory #6A):**
   - `ReactiveService`, `service_trace_invariant`, `service_stream_append`
     (zero `Diverges` needed in the core: every finite event stream preserves `Inv`
     and stays within `evs.length * budget`)

4. **Share-Nothing Linear-Message Actors (Theory #6B):**
   - Exclusive buffer ownership (`BufOwner`), bounded mailboxes with backpressure,
     and explicit drop/cancel conservation (`delivered + inFlight + dropped = sent`)
   - `owner_transfer_sound`, `mailbox_conservation`, `actor_trace_conservation`,
     `actor_race_freedom`
   - Fail-closed negative controls: `use_after_send_refuted`, `mailbox_leak_refuted`

5. **Disjoint `par_for` Determinism (Theory #6C):**
   - Explicit `readFootprint` + `writeFootprint` (`Span`) Bernstein disjointness
   - `par_task_commute`, `par_for_schedule_independent` (exact bit-for-bit final
     memory equality across ALL permutations `List.Perm`)
   - Fail-closed negative control: `overlapping_par_for_rejected`

6. **Region-Linear Interaction-Net Active-Pair Confluence Bridge:**
   - Aligned with `OnixResearch/inets` (`proofs/inets/InteractionNets.lean`'s
     `INet.StrongConfluent` / `INet.Indep` simultaneous-firing abstraction, while
     keeping `proofs/inets/` out of `noble-pcc`'s mandatory SSA checker dependencies)
   - Narrowed region-indexed linear agents with explicit read/write footprints and
     NO implicit `DUP` on writable buffer regions
   - `inet_region_active_pair_confluent` (exact diamond property on memory, linear
     agent map, fired redex set, and work accounting),
     `inet_region_strong_confluent` (exact step-count confluence & unique normal forms),
     `inet_batch_schedule_confluent` (simultaneous firing & work/span bounds across
     arbitrary permutations), and `dup_writable_region_refuted`
-/

namespace NobleOmniActorsSem

/-! ============================================================================
    SECTION 0: Shared Primitive Types & List Helpers
    ============================================================================ -/

abbrev Addr := Nat
abbrev Mem := Addr → UInt8

/-- Memory barrier kinds emitted on bare-metal DMA boundaries. -/
inductive FenceKind where
  | lfence
  | sfence
  | mfence
  deriving DecidableEq, Repr

/-- Observable I/O, DMA, host, and actor events recorded on finite execution traces. -/
inductive IoEvent where
  | dmaFetch   (descId : Nat) (payload : Nat)
  | dmaPublish (descId : Nat) (len : Nat)
  | fence      (kind : FenceKind)
  | hostReq    (handleId : Nat) (opTag : Nat) (arg : Nat)
  | hostResp   (handleId : Nat) (status : Nat) (val : Nat)
  | actorSend  (src : Nat) (dst : Nat) (bufId : Nat)
  | actorRecv  (dst : Nat) (bufId : Nat)
  deriving DecidableEq, Repr

/-- Machine state for observable-event programs: scalar registers, linear byte memory,
    and bounded execution step counter. -/
structure State where
  regs  : Nat → Nat
  mem   : Mem
  steps : Nat

def State.setReg (s : State) (r v : Nat) : State :=
  { s with regs := fun x => if x = r then v else s.regs x }

def State.writeByte (s : State) (a : Addr) (b : UInt8) : State :=
  { s with mem := fun x => if x = a then b else s.mem x }

private theorem pairwise_of_perm {α : Type} {R : α → α → Prop}
    (hSym : ∀ a b, R a b → R b a) :
    ∀ {l1 l2 : List α}, List.Perm l1 l2 → List.Pairwise R l1 → List.Pairwise R l2
  | _, _, .nil, h => h
  | _, _, .cons x hPerm, hP => by
      cases hP with
      | cons hAll hTail =>
        refine List.Pairwise.cons ?_ (pairwise_of_perm hSym hPerm hTail)
        intro y hy
        exact hAll y (hPerm.symm.subset hy)
  | _, _, .swap x y l, hP => by
      cases hP with
      | cons hY hTail =>
        cases hTail with
        | cons hX hL =>
          refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ hL)
          · intro z hz
            cases hz with
            | head => exact hSym y x (hY x (List.Mem.head l))
            | tail _ hz' => exact hX z hz'
          · intro z hz
            exact hY z (List.Mem.tail x hz)
  | _, _, .trans h1 h2, hP =>
      pairwise_of_perm hSym h2 (pairwise_of_perm hSym h1 hP)

/-! ============================================================================
    SECTION 1: Omnisemantics over Finite Observable Event Traces (Theory #4A)
    ============================================================================ -/

/-- Structured observable-event programs with adversarial external reads.
    External/device/host reads carry an explicit admissibility predicate
    `admissible : State → Nat → Prop` and an observable event constructor. -/
inductive EventProg where
  | skip
  | pure    (f : State → State) (cost : Nat)
  | emit    (ev : State → IoEvent)
  | extRead (dstReg : Nat) (admissible : State → Nat → Prop) (mkEvent : State → Nat → IoEvent)
  | seq     (p1 p2 : EventProg)
  | branch  (cond : State → Bool) (pThen pElse : EventProg)
  | loop    (fuel : Nat) (cond : State → Bool) (body : EventProg)

/-- Bounded-fuel loop helper for omnisemantics. -/
def omniLoop (bodySem : State → (State → List IoEvent → Prop) → Prop)
    (cond : State → Bool) : Nat → State → (State → List IoEvent → Prop) → Prop
  | 0, s, Q => Q s []
  | n + 1, s, Q =>
      if cond s = true then
        bodySem s (fun s1 tr1 =>
          omniLoop bodySem cond n s1 (fun s2 tr2 => Q s2 (tr1 ++ tr2)))
      else
        Q s []

/-- **Omnisemantics** over finite observable event traces.
    External/device/host reads (`extRead`) are universally quantified over ALL
    admissible replies (with a non-vacuity witness `∃ v, admissible s v`), enabling
    clean forward refinement under nondeterministic devices/hosts without coinduction
    or interaction trees. -/
def omniExec : EventProg → State → (State → List IoEvent → Prop) → Prop
  | .skip, s, Q => Q s []
  | .pure f cost, s, Q => Q { f s with steps := (f s).steps + cost } []
  | .emit ev, s, Q => Q { s with steps := s.steps + 1 } [ev s]
  | .extRead dstReg admissible mkEvent, s, Q =>
      (∃ v, admissible s v) ∧
      ∀ v, admissible s v →
        Q { s.setReg dstReg v with steps := s.steps + 1 } [mkEvent s v]
  | .seq p1 p2, s, Q =>
      omniExec p1 s (fun s1 tr1 =>
        omniExec p2 s1 (fun s2 tr2 => Q s2 (tr1 ++ tr2)))
  | .branch cond pThen pElse, s, Q =>
      if cond s = true then omniExec pThen s Q else omniExec pElse s Q
  | .loop fuel cond body, s, Q =>
      omniLoop (omniExec body) cond fuel s Q

private theorem omniLoop_conseq
    {bodySem : State → (State → List IoEvent → Prop) → Prop}
    (hBodyMono : ∀ s Q1 Q2, bodySem s Q1 → (∀ s' tr, Q1 s' tr → Q2 s' tr) → bodySem s Q2)
    {cond : State → Bool} :
    ∀ fuel s {Q1 Q2 : State → List IoEvent → Prop},
      omniLoop bodySem cond fuel s Q1 →
      (∀ s' tr, Q1 s' tr → Q2 s' tr) →
      omniLoop bodySem cond fuel s Q2
  | 0, s, _, _, hExec, hImpl => hImpl s [] hExec
  | n + 1, s, _, _, hExec, hImpl => by
      simp only [omniLoop] at hExec ⊢
      cases hC : cond s with
      | true =>
          simp only [hC, ite_true] at hExec ⊢
          refine hBodyMono s _ _ hExec (fun s1 tr1 hLoop => ?_)
          exact omniLoop_conseq hBodyMono n s1 hLoop (fun s2 tr2 hQ => hImpl s2 (tr1 ++ tr2) hQ)
      | false =>
          simp only [hC, Bool.false_eq_true, ite_false] at hExec ⊢
          exact hImpl s [] hExec

/-- Consequence / subsumption (monotonicity of `omniExec` in its postcondition). -/
theorem omni_conseq :
    ∀ {p : EventProg} {s : State} {Q1 Q2 : State → List IoEvent → Prop},
      omniExec p s Q1 →
      (∀ s' tr, Q1 s' tr → Q2 s' tr) →
      omniExec p s Q2
  | .skip, _, _, _, hExec, hImpl => hImpl _ _ hExec
  | .pure _ _, _, _, _, hExec, hImpl => hImpl _ _ hExec
  | .emit _, _, _, _, hExec, hImpl => hImpl _ _ hExec
  | .extRead _ _ _, _, _, _, ⟨hEx, hAll⟩, hImpl =>
      ⟨hEx, fun v hv => hImpl _ _ (hAll v hv)⟩
  | .seq p1 p2, _, _, _, hExec, hImpl =>
      omni_conseq (p := p1) hExec (fun _ tr1 hP2 =>
        omni_conseq (p := p2) hP2 (fun s2 tr2 hQ => hImpl s2 (tr1 ++ tr2) hQ))
  | .branch cond pThen pElse, s, _, _, hExec, hImpl => by
      simp only [omniExec] at hExec ⊢
      cases hC : cond s with
      | true =>
          simp only [hC, ite_true] at hExec ⊢
          exact omni_conseq (p := pThen) hExec hImpl
      | false =>
          simp only [hC, Bool.false_eq_true, ite_false] at hExec ⊢
          exact omni_conseq (p := pElse) hExec hImpl
  | .loop fuel cond body, s, _, _, hExec, hImpl =>
      omniLoop_conseq (bodySem := omniExec body) (cond := cond)
        (fun s' _ _ h1 h2 => omni_conseq (p := body) (s := s') h1 h2) fuel s hExec hImpl

/-- Compositional sequencing rule for omnisemantics. -/
theorem omni_seq {p1 p2 : EventProg} {s : State}
    {Q1 Q2 : State → List IoEvent → Prop}
    (h1 : omniExec p1 s Q1)
    (h2 : ∀ s1 tr1, Q1 s1 tr1 → omniExec p2 s1 (fun s2 tr2 => Q2 s2 (tr1 ++ tr2))) :
    omniExec (.seq p1 p2) s Q2 := by
  simp only [omniExec]
  exact omni_conseq (p := p1) h1 h2

/-- Compositional branching rule for omnisemantics. -/
theorem omni_if {cond : State → Bool} {pThen pElse : EventProg}
    {s : State} {Q : State → List IoEvent → Prop}
    (hThen : cond s = true → omniExec pThen s Q)
    (hElse : cond s = false → omniExec pElse s Q) :
    omniExec (.branch cond pThen pElse) s Q := by
  simp only [omniExec]
  cases hC : cond s with
  | true => simp [hThen hC]
  | false => simp [hElse hC]

private theorem omni_loop_aux {cond : State → Bool} {body : EventProg}
    {Inv : Nat → State → List IoEvent → Prop}
    {Q : State → List IoEvent → Prop}
    (hStep : ∀ k s tr, Inv (k + 1) s tr → cond s = true →
      omniExec body s (fun s1 tr1 => Inv k s1 (tr ++ tr1)))
    (hExit : ∀ k s tr, Inv k s tr → (k = 0 ∨ cond s = false) → Q s tr) :
    ∀ fuel s tr0, Inv fuel s tr0 →
      omniLoop (omniExec body) cond fuel s (fun s' tr => Q s' (tr0 ++ tr))
  | 0, s, tr0, hInv => by
      simp only [omniLoop, List.append_nil]
      exact hExit 0 s tr0 hInv (Or.inl rfl)
  | n + 1, s, tr0, hInv => by
      simp only [omniLoop]
      cases hC : cond s with
      | false =>
          simp only [Bool.false_eq_true, ite_false, List.append_nil]
          exact hExit (n + 1) s tr0 hInv (Or.inr hC)
      | true =>
          simp only [ite_true]
          have hBody := hStep n s tr0 hInv hC
          refine omni_conseq (p := body) hBody (fun s1 tr1 hInv1 => ?_)
          have hRec := omni_loop_aux hStep hExit n s1 (tr0 ++ tr1) hInv1
          refine omniLoop_conseq (bodySem := omniExec body) (cond := cond)
            (fun s' _ _ h1 h2 => omni_conseq (p := body) (s := s') h1 h2) n s1 hRec ?_
          intro s2 tr2 hQ
          simpa [List.append_assoc] using hQ

/-- Compositional bounded iteration rule for omnisemantics. -/
theorem omni_loop {fuel : Nat} {cond : State → Bool} {body : EventProg}
    {Inv : Nat → State → List IoEvent → Prop}
    {s : State} {Q : State → List IoEvent → Prop}
    (hInit : Inv fuel s [])
    (hStep : ∀ k s' tr, Inv (k + 1) s' tr → cond s' = true →
      omniExec body s' (fun s1 tr1 => Inv k s1 (tr ++ tr1)))
    (hExit : ∀ k s' tr, Inv k s' tr → (k = 0 ∨ cond s' = false) → Q s' tr) :
    omniExec (.loop fuel cond body) s Q := by
  have h := omni_loop_aux hStep hExit fuel s [] hInit
  exact omniLoop_conseq (bodySem := omniExec body) (cond := cond)
    (fun s' _ _ h1 h2 => omni_conseq (p := body) (s := s') h1 h2) fuel s h
    (fun s' tr hQ => by simpa using hQ)

/-- Concrete existential big-step execution under one specific adversarial
    device/host reply sequence. -/
inductive concreteExec : EventProg → State → State → List IoEvent → Prop where
  | skip {s : State} :
      concreteExec .skip s s []
  | pure {f : State → State} {cost : Nat} {s : State} :
      concreteExec (.pure f cost) s { f s with steps := (f s).steps + cost } []
  | emit {ev : State → IoEvent} {s : State} :
      concreteExec (.emit ev) s { s with steps := s.steps + 1 } [ev s]
  | extRead {dstReg : Nat} {admissible : State → Nat → Prop} {mkEvent : State → Nat → IoEvent}
      {s : State} {v : Nat} :
      admissible s v →
      concreteExec (.extRead dstReg admissible mkEvent) s
        { s.setReg dstReg v with steps := s.steps + 1 } [mkEvent s v]
  | seq {p1 p2 : EventProg} {s0 s1 s2 : State} {tr1 tr2 : List IoEvent} :
      concreteExec p1 s0 s1 tr1 →
      concreteExec p2 s1 s2 tr2 →
      concreteExec (.seq p1 p2) s0 s2 (tr1 ++ tr2)
  | branchTrue {cond : State → Bool} {pThen pElse : EventProg} {s s' : State} {tr : List IoEvent} :
      cond s = true →
      concreteExec pThen s s' tr →
      concreteExec (.branch cond pThen pElse) s s' tr
  | branchFalse {cond : State → Bool} {pThen pElse : EventProg} {s s' : State} {tr : List IoEvent} :
      cond s = false →
      concreteExec pElse s s' tr →
      concreteExec (.branch cond pThen pElse) s s' tr
  | loopZero {cond : State → Bool} {body : EventProg} {s : State} :
      concreteExec (.loop 0 cond body) s s []
  | loopStop {n : Nat} {cond : State → Bool} {body : EventProg} {s : State} :
      cond s = false →
      concreteExec (.loop (n + 1) cond body) s s []
  | loopStep {n : Nat} {cond : State → Bool} {body : EventProg}
      {s0 s1 s2 : State} {tr1 tr2 : List IoEvent} :
      cond s0 = true →
      concreteExec body s0 s1 tr1 →
      concreteExec (.loop n cond body) s1 s2 tr2 →
      concreteExec (.loop (n + 1) cond body) s0 s2 (tr1 ++ tr2)

/-- Adequacy: any concrete execution under ANY adversarial reply sequence satisfies
    every postcondition proved in `omniExec`. -/
theorem omni_sound_for_concrete {p : EventProg} {s s' : State} {tr : List IoEvent}
    {Q : State → List IoEvent → Prop}
    (hOmni : omniExec p s Q)
    (hConc : concreteExec p s s' tr) :
    Q s' tr := by
  induction hConc generalizing Q with
  | skip => exact hOmni
  | pure => exact hOmni
  | emit => exact hOmni
  | extRead hAdm => exact hOmni.2 _ hAdm
  | seq _ _ ih1 ih2 => exact ih2 (ih1 hOmni)
  | branchTrue hC _ ih =>
      simp only [omniExec, hC, ite_true] at hOmni
      exact ih hOmni
  | branchFalse hC _ ih =>
      simp only [omniExec, hC, Bool.false_eq_true, ite_false] at hOmni
      exact ih hOmni
  | loopZero => exact hOmni
  | loopStop hC =>
      simp only [omniExec, omniLoop, hC, Bool.false_eq_true, ite_false] at hOmni
      exact hOmni
  | loopStep hC _ _ ihBody ihRest =>
      simp only [omniExec, omniLoop, hC, ite_true] at hOmni
      exact ihRest (ihBody hOmni)

/-- Forward omnisemantics refinement between a concrete program `pConc` and an
    abstract specification program `pAbs` under state simulation relation `R`. -/
def OmniRefines (R : State → State → Prop) (pConc pAbs : EventProg) : Prop :=
  ∀ sC sA QAbs, R sC sA → omniExec pAbs sA QAbs →
    omniExec pConc sC (fun sC' tr => ∃ sA', R sC' sA' ∧ QAbs sA' tr)

/-- **Forward Refinement Soundness (`omni_refinement_sound`):**
    If `pConc` forward-refines `pAbs` under `R`, then for ANY related initial states
    `R sC sA`, ANY abstract omnisemantics property `omniExec pAbs sA QAbs`, and ANY
    concrete execution `concreteExec pConc sC sC' tr` (under arbitrary adversarial
    device/host replies), there exists a simulated abstract post-state `sA'` satisfying
    BOTH `R sC' sA'` and `QAbs sA' tr` with the exact same observable event trace `tr`. -/
theorem omni_refinement_sound {R : State → State → Prop} {pConc pAbs : EventProg}
    (hRef : OmniRefines R pConc pAbs)
    {sC sA sC' : State} {tr : List IoEvent} {QAbs : State → List IoEvent → Prop}
    (hRel : R sC sA)
    (hAbs : omniExec pAbs sA QAbs)
    (hConc : concreteExec pConc sC sC' tr) :
    ∃ sA', R sC' sA' ∧ QAbs sA' tr :=
  omni_sound_for_concrete (hRef sC sA QAbs hRel hAbs) hConc

/-- Forward refinement composes over sequential composition (`seq`). -/
theorem omni_refinement_seq {R : State → State → Prop}
    {pC1 pC2 pA1 pA2 : EventProg}
    (h1 : OmniRefines R pC1 pA1)
    (h2 : OmniRefines R pC2 pA2) :
    OmniRefines R (.seq pC1 pC2) (.seq pA1 pA2) := by
  intro sC sA QAbs hRel hAbs
  have hC1 := h1 sC sA _ hRel hAbs
  refine omni_seq hC1 ?_
  intro sC1 tr1 hMid
  rcases hMid with ⟨sA1, hRel1, hA2⟩
  exact h2 sC1 sA1 (fun sA2 tr2 => QAbs sA2 (tr1 ++ tr2)) hRel1 hA2

/-- Forward refinement composes over conditional branches (`branch`) when guards agree. -/
theorem omni_refinement_if {R : State → State → Prop}
    {condC condA : State → Bool} {pCT pCE pAT pAE : EventProg}
    (hCond : ∀ sC sA, R sC sA → condC sC = condA sA)
    (hThen : OmniRefines R pCT pAT)
    (hElse : OmniRefines R pCE pAE) :
    OmniRefines R (.branch condC pCT pCE) (.branch condA pAT pAE) := by
  intro sC sA QAbs hRel hAbs
  simp only [omniExec] at hAbs ⊢
  rw [hCond sC sA hRel]
  cases hC : condA sA with
  | true =>
      simp only [hC, ite_true] at hAbs ⊢
      exact hThen sC sA QAbs hRel hAbs
  | false =>
      simp only [hC, Bool.false_eq_true, ite_false] at hAbs ⊢
      exact hElse sC sA QAbs hRel hAbs

/-- Forward refinement for external reads when every concrete admissible reply is
    admitted by the abstract oracle and produces the same observable event. -/
theorem omni_refinement_extRead {R : State → State → Prop}
    {dstReg : Nat}
    {admC admA : State → Nat → Prop}
    {evC evA : State → Nat → IoEvent}
    (hEx : ∀ sC sA, R sC sA → (∃ v, admA sA v) → ∃ v, admC sC v)
    (hSub : ∀ sC sA v, R sC sA → admC sC v → admA sA v)
    (hEv : ∀ sC sA v, R sC sA → admC sC v → evC sC v = evA sA v)
    (hStepR : ∀ sC sA v, R sC sA → admC sC v →
      R { sC.setReg dstReg v with steps := sC.steps + 1 }
        { sA.setReg dstReg v with steps := sA.steps + 1 }) :
    OmniRefines R (.extRead dstReg admC evC) (.extRead dstReg admA evA) := by
  intro sC sA QAbs hRel hAbs
  rcases hAbs with ⟨hExA, hAllA⟩
  refine ⟨hEx sC sA hRel hExA, ?_⟩
  intro v hvC
  refine ⟨{ sA.setReg dstReg v with steps := sA.steps + 1 }, hStepR sC sA v hRel hvC, ?_⟩
  rw [hEv sC sA v hRel hvC]
  exact hAllA v (hSub sC sA v hRel hvC)

/-- Forward refinement composes over bounded loops (`loop`). -/
theorem omni_refinement_loop {R : State → State → Prop}
    {condC condA : State → Bool} {bodyC bodyA : EventProg}
    (hCond : ∀ sC sA, R sC sA → condC sC = condA sA)
    (hBody : OmniRefines R bodyC bodyA) :
    ∀ fuel : Nat, OmniRefines R (.loop fuel condC bodyC) (.loop fuel condA bodyA)
  | 0 => by
      intro sC sA QAbs hRel hAbs
      exact ⟨sA, hRel, hAbs⟩
  | n + 1 => by
      intro sC sA QAbs hRel hAbs
      simp only [omniExec, omniLoop] at hAbs ⊢
      rw [hCond sC sA hRel]
      cases hC : condA sA with
      | false =>
          simp only [hC, Bool.false_eq_true, ite_false] at hAbs ⊢
          exact ⟨sA, hRel, hAbs⟩
      | true =>
          simp only [hC, ite_true] at hAbs ⊢
          have hCBody := hBody sC sA _ hRel hAbs
          refine omni_conseq (p := bodyC) hCBody ?_
          intro sC1 tr1 hMid
          rcases hMid with ⟨sA1, hRel1, hLoopA⟩
          exact omni_refinement_loop hCond hBody n sC1 sA1
            (fun sA2 tr2 => QAbs sA2 (tr1 ++ tr2)) hRel1 hLoopA

/-- End-to-end omnisemantics demonstration: bare-metal VirtIO RX acquire fence +
    adversarial DMA payload fetch (`extRead` universally quantified over ALL payloads
    `v ≤ maxLen`) + release fence + descriptor publish, certified purely via `omni_seq`. -/
def dmaRxCycleProg (descId maxLen dstReg : Nat) : EventProg :=
  .seq (.emit (fun _ => .fence .lfence))
    (.seq (.extRead dstReg (fun _ v => v ≤ maxLen) (fun _ v => .dmaFetch descId v))
      (.seq (.emit (fun _ => .fence .sfence))
        (.emit (fun s => .dmaPublish descId (s.regs dstReg)))))

theorem omni_dma_rx_cycle_sound (descId maxLen dstReg : Nat) (s0 : State) :
    omniExec (dmaRxCycleProg descId maxLen dstReg) s0
      (fun s' tr =>
        s'.regs dstReg ≤ maxLen ∧
        s'.steps = s0.steps + 4 ∧
        tr = [.fence .lfence, .dmaFetch descId (s'.regs dstReg),
              .fence .sfence, .dmaPublish descId (s'.regs dstReg)]) := by
  unfold dmaRxCycleProg
  refine omni_seq (Q1 := fun s1 tr1 => s1 = { s0 with steps := s0.steps + 1 } ∧ tr1 = [.fence .lfence]) ?_ ?_
  · exact ⟨rfl, rfl⟩
  · intro s1 tr1 ⟨hs1, htr1⟩
    subst hs1 htr1
    refine omni_seq
      (Q1 := fun s2 tr2 =>
        s2.regs dstReg ≤ maxLen ∧
        s2.steps = s0.steps + 2 ∧
        tr2 = [.dmaFetch descId (s2.regs dstReg)]) ?_ ?_
    · refine ⟨⟨0, Nat.zero_le maxLen⟩, ?_⟩
      intro v hv
      refine ⟨?_, ?_, ?_⟩
      · simp [State.setReg, hv]
      · simp [Nat.add_assoc]
      · simp [State.setReg]
    · intro s2 tr2 ⟨hBound, hSteps2, htr2⟩
      subst htr2
      refine omni_seq
        (Q1 := fun s3 tr3 =>
          s3.regs dstReg = s2.regs dstReg ∧
          s3.steps = s0.steps + 3 ∧
          tr3 = [.fence .sfence]) ?_ ?_
      · exact ⟨rfl, by simp [hSteps2, Nat.add_assoc], rfl⟩
      · intro s3 tr3 ⟨hReg3, hSteps3, htr3⟩
        subst htr3
        refine ⟨?_, ?_, ?_⟩
        · simp [hReg3, hBound]
        · simp [hSteps3, Nat.add_assoc]
        · simp [hReg3]

/-! ============================================================================
    SECTION 2: Unified Linear Typestate Tokens (Theory #4B — DMA + Host I/O)
    ============================================================================ -/

/-- Generic finite linear token ledger mapping token IDs `0 .. cap - 1` to typestate `α`. -/
structure TokenLedger (α : Type) where
  cap   : Nat
  state : Nat → α

/-- Count how many IDs in `0 .. n - 1` satisfy predicate `P`. -/
def countWhere {α : Type} (f : Nat → α) (P : α → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countWhere f P n + (if P (f n) then 1 else 0)

/-- Count tokens in `L` matching predicate `P`. -/
def TokenLedger.count {α : Type} (L : TokenLedger α) (P : α → Bool) : Nat :=
  countWhere L.state P L.cap

/-- Linearly transition token `id` to state `next`, preserving ledger capacity and all
    other tokens. -/
def TokenLedger.transition {α : Type} (L : TokenLedger α) (id : Nat) (next : α) :
    TokenLedger α where
  cap   := L.cap
  state := fun x => if x = id then next else L.state x

private theorem countWhere_congr {α : Type} {f g : Nat → α} {P : α → Bool} :
    ∀ n, (∀ i, i < n → f i = g i) → countWhere f P n = countWhere g P n
  | 0, _ => rfl
  | n + 1, hEq => by
      simp only [countWhere]
      have hPrev : countWhere f P n = countWhere g P n :=
        countWhere_congr n (fun i hi => hEq i (Nat.lt_succ_of_lt hi))
      have hLast : f n = g n := hEq n (Nat.lt_succ_self n)
      rw [hPrev, hLast]

private theorem countWhere_true {α : Type} (f : Nat → α) :
    ∀ n, countWhere f (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => by
      simp only [countWhere, ite_true]
      rw [countWhere_true f n]

private theorem countWhere_false {α : Type} (f : Nat → α) (P : α → Bool)
    (hF : ∀ i, P (f i) = false) : ∀ n, countWhere f P n = 0
  | 0 => rfl
  | n + 1 => by
      simp only [countWhere, hF n, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact countWhere_false f P hF n

private theorem countWhere_add_disjoint {α : Type} (f : Nat → α) (P Q : α → Bool)
    (hDisj : ∀ a, (P a && Q a) = false) :
    ∀ n, countWhere f P n + countWhere f Q n = countWhere f (fun a => P a || Q a) n
  | 0 => rfl
  | n + 1 => by
      simp only [countWhere]
      have ih := countWhere_add_disjoint f P Q hDisj n
      have hd := hDisj (f n)
      by_cases hP : P (f n) = true <;> by_cases hQ : Q (f n) = true <;> simp_all <;> omega

private theorem countWhere_update_lt {α : Type} (f : Nat → α) (P : α → Bool) (id : Nat) (next : α) :
    ∀ n, id < n →
      countWhere (fun x => if x = id then next else f x) P n + (if P (f id) then 1 else 0) =
      countWhere f P n + (if P next then 1 else 0)
  | 0, h => absurd h (Nat.not_lt_zero id)
  | n + 1, h => by
      simp only [countWhere]
      by_cases hEq : n = id
      · subst hEq
        have hSame : countWhere (fun x => if x = n then next else f x) P n = countWhere f P n :=
          countWhere_congr n (fun i hi => by simp [Nat.ne_of_lt hi])
        simp only [ite_true, hSame]
        omega
      · have hLt : id < n := by omega
        have ih := countWhere_update_lt f P id next n hLt
        simp only [hEq, ite_false]
        omega

/-- **Generic Linear Token Conservation Law (`token_ledger_conservation`):**
    For any token `id < L.cap`, transitioning `id` to `next` updates `L.count P` by
    the exact delta `(if P next then 1 else 0) - (if P (L.state id) then 1 else 0)`,
    and preserves total token capacity (`L'.count (fun _ => true) = L.cap`). -/
theorem token_ledger_conservation {α : Type} (L : TokenLedger α) (id : Nat) (next : α)
    (hId : id < L.cap) (P : α → Bool) :
    (L.transition id next).count P + (if P (L.state id) then 1 else 0) =
      L.count P + (if P next then 1 else 0) ∧
    (L.transition id next).count (fun _ => true) = L.cap := by
  refine ⟨?_, ?_⟩
  · exact countWhere_update_lt L.state P id next L.cap hId
  · exact countWhere_true (L.transition id next).state L.cap

/-! ### 2A. VirtIO DMA Descriptor Typestate (`Free → Avail → Used(len, fetched) → Free`) -/

inductive DmaTokenState where
  | free
  | avail
  | used (len : Nat) (fetched : Bool)
  deriving DecidableEq, Repr

def DmaTokenState.isFree : DmaTokenState → Bool
  | .free => true
  | _ => false

def DmaTokenState.isAvail : DmaTokenState → Bool
  | .avail => true
  | _ => false

def DmaTokenState.isUsed : DmaTokenState → Bool
  | .used _ _ => true
  | _ => false

abbrev DmaLedger := TokenLedger DmaTokenState

def DmaLedger.countFree  (L : DmaLedger) : Nat := TokenLedger.count L DmaTokenState.isFree
def DmaLedger.countAvail (L : DmaLedger) : Nat := TokenLedger.count L DmaTokenState.isAvail
def DmaLedger.countUsed  (L : DmaLedger) : Nat := TokenLedger.count L DmaTokenState.isUsed

private theorem dma_counts_sum (L : DmaLedger) :
    L.countFree + L.countAvail + L.countUsed = L.cap := by
  unfold DmaLedger.countFree DmaLedger.countAvail DmaLedger.countUsed TokenLedger.count
  have h1 : countWhere L.state DmaTokenState.isFree L.cap +
            countWhere L.state DmaTokenState.isAvail L.cap =
            countWhere L.state (fun a => a.isFree || a.isAvail) L.cap :=
    countWhere_add_disjoint L.state DmaTokenState.isFree DmaTokenState.isAvail
      (fun a => by cases a <;> rfl) L.cap
  have h2 : countWhere L.state (fun a => a.isFree || a.isAvail) L.cap +
            countWhere L.state DmaTokenState.isUsed L.cap =
            countWhere L.state (fun a => (a.isFree || a.isAvail) || a.isUsed) L.cap :=
    countWhere_add_disjoint L.state (fun a => a.isFree || a.isAvail) DmaTokenState.isUsed
      (fun a => by cases a <;> rfl) L.cap
  have hAll : (fun a : DmaTokenState => (a.isFree || a.isAvail) || a.isUsed) = fun _ => true := by
    funext a; cases a <;> rfl
  rw [h1, h2, hAll, countWhere_true]

/-- VirtIO DMA descriptor lifecycle operations enforcing single-read `fetch` copy-out. -/
inductive DmaOp where
  | publishAvail   (id : Nat) (len : Nat)
  | deviceComplete (id : Nat) (len : Nat)
  | fetchCopyOut   (id : Nat) (payload : Nat)
  | reclaimFree    (id : Nat)
  deriving DecidableEq, Repr

/-- Valid single-step VirtIO DMA descriptor transitions with explicit memory barriers. -/
inductive DmaStep : DmaOp → DmaLedger → DmaLedger → List IoEvent → Prop where
  | publishAvail {L : DmaLedger} {id len : Nat} :
      id < L.cap →
      L.state id = .free →
      DmaStep (.publishAvail id len) L (TokenLedger.transition L id .avail)
        [.fence .sfence, .dmaPublish id len]
  | deviceComplete {L : DmaLedger} {id len : Nat} :
      id < L.cap →
      L.state id = .avail →
      DmaStep (.deviceComplete id len) L (TokenLedger.transition L id (.used len false)) []
  | fetchCopyOut {L : DmaLedger} {id len payload : Nat} :
      id < L.cap →
      L.state id = .used len false →
      DmaStep (.fetchCopyOut id payload) L (TokenLedger.transition L id (.used len true))
        [.fence .lfence, .dmaFetch id payload]
  | reclaimFree {L : DmaLedger} {id len : Nat} :
      id < L.cap →
      L.state id = .used len true →
      DmaStep (.reclaimFree id) L (TokenLedger.transition L id .free) []

/-- Multi-step VirtIO DMA descriptor trace. -/
inductive DmaTrace : List DmaOp → DmaLedger → DmaLedger → List IoEvent → Prop where
  | nil {L : DmaLedger} : DmaTrace [] L L []
  | cons {op ops} {L0 L1 L2 : DmaLedger} {tr1 tr2 : List IoEvent} :
      DmaStep op L0 L1 tr1 →
      DmaTrace ops L1 L2 tr2 →
      DmaTrace (op :: ops) L0 L2 (tr1 ++ tr2)

/-- **VirtIO DMA Descriptor Conservation (`dma_token_conservation`):**
    Every valid DMA transition preserves total capacity and exact descriptor conservation
    `countFree + countAvail + countUsed = cap`. -/
theorem dma_token_conservation {op : DmaOp} {L L' : DmaLedger} {tr : List IoEvent}
    (hStep : DmaStep op L L' tr) :
    L'.cap = L.cap ∧ L'.countFree + L'.countAvail + L'.countUsed = L.cap := by
  cases hStep with
  | publishAvail _ _ => exact ⟨rfl, dma_counts_sum _⟩
  | deviceComplete _ _ => exact ⟨rfl, dma_counts_sum _⟩
  | fetchCopyOut _ _ => exact ⟨rfl, dma_counts_sum _⟩
  | reclaimFree _ _ => exact ⟨rfl, dma_counts_sum _⟩

/-- Multi-step VirtIO DMA descriptor conservation over arbitrary traces. -/
theorem dma_trace_conservation {ops : List DmaOp} {L L' : DmaLedger} {tr : List IoEvent}
    (hTr : DmaTrace ops L L' tr) :
    L'.cap = L.cap ∧ L'.countFree + L'.countAvail + L'.countUsed = L.cap := by
  induction hTr with
  | nil => exact ⟨rfl, dma_counts_sum _⟩
  | cons hStep _ ih =>
      have h1 := dma_token_conservation hStep
      refine ⟨ih.1.trans h1.1, ?_⟩
      rw [← h1.1]
      exact ih.2

/-- **Fail-Closed Negative Control (`double_fetch_disallowed`):**
    Once a `Used` DMA descriptor has been copied out once (`fetched = true`),
    a second `fetchCopyOut` on the same descriptor cycle is mathematically impossible
    (enforcing copy-out → validate → use, zero TOCTOU double-fetch). -/
theorem double_fetch_disallowed {L : DmaLedger} {id len payload : Nat}
    (hAlreadyFetched : L.state id = .used len true) :
    ¬ ∃ L' tr, DmaStep (.fetchCopyOut id payload) L L' tr := by
  rintro ⟨L', tr, hStep⟩
  cases hStep with
  | fetchCopyOut _ hNotFetched =>
      rw [hAlreadyFetched] at hNotFetched
      cases hNotFetched

/-! ### 2B. General-Purpose Host I/O Handles (`Closed → Open → PendingIO → Ready → Closed`) -/

inductive HostHandleState where
  | closed
  | openIdle
  | pendingIO (reqId : Nat)
  | ready     (reqId : Nat) (status : Nat)
  deriving DecidableEq, Repr

def HostHandleState.isClosed : HostHandleState → Bool
  | .closed => true
  | _ => false

def HostHandleState.isOpen : HostHandleState → Bool
  | .openIdle => true
  | _ => false

def HostHandleState.isPending : HostHandleState → Bool
  | .pendingIO _ => true
  | _ => false

def HostHandleState.isReady : HostHandleState → Bool
  | .ready _ _ => true
  | _ => false

/-- Host I/O handle ledger with explicit submitted / completed / cancelled accounting. -/
structure HostLedger where
  tokens    : TokenLedger HostHandleState
  submitted : Nat
  completed : Nat
  cancelled : Nat

def HostLedger.countClosed  (hl : HostLedger) : Nat := hl.tokens.count HostHandleState.isClosed
def HostLedger.countOpen    (hl : HostLedger) : Nat := hl.tokens.count HostHandleState.isOpen
def HostLedger.countPending (hl : HostLedger) : Nat := hl.tokens.count HostHandleState.isPending
def HostLedger.countReady   (hl : HostLedger) : Nat := hl.tokens.count HostHandleState.isReady

/-- Invariant for host I/O handle lifecycles: handle conservation AND exact I/O
    request/cancellation conservation (`completed + cancelled + pending = submitted`). -/
structure HostLedgerInv (hl : HostLedger) : Prop where
  tokenSum  : hl.countClosed + hl.countOpen + hl.countPending + hl.countReady = hl.tokens.cap
  ioBalance : hl.completed + hl.cancelled + hl.countPending = hl.submitted

private theorem host_counts_sum (T : TokenLedger HostHandleState) :
    T.count HostHandleState.isClosed + T.count HostHandleState.isOpen +
    T.count HostHandleState.isPending + T.count HostHandleState.isReady = T.cap := by
  unfold TokenLedger.count
  have h1 : countWhere T.state HostHandleState.isClosed T.cap +
            countWhere T.state HostHandleState.isOpen T.cap =
            countWhere T.state (fun a => a.isClosed || a.isOpen) T.cap :=
    countWhere_add_disjoint T.state _ _ (fun a => by cases a <;> rfl) T.cap
  have h2 : countWhere T.state (fun a => a.isClosed || a.isOpen) T.cap +
            countWhere T.state HostHandleState.isPending T.cap =
            countWhere T.state (fun a => (a.isClosed || a.isOpen) || a.isPending) T.cap :=
    countWhere_add_disjoint T.state _ _ (fun a => by cases a <;> rfl) T.cap
  have h3 : countWhere T.state (fun a => (a.isClosed || a.isOpen) || a.isPending) T.cap +
            countWhere T.state HostHandleState.isReady T.cap =
            countWhere T.state (fun a => ((a.isClosed || a.isOpen) || a.isPending) || a.isReady) T.cap :=
    countWhere_add_disjoint T.state _ _ (fun a => by cases a <;> rfl) T.cap
  have hAll :
      (fun a : HostHandleState => ((a.isClosed || a.isOpen) || a.isPending) || a.isReady) =
      fun _ => true := by
    funext a; cases a <;> rfl
  rw [h1, h2, h3, hAll, countWhere_true]

/-- Initial host ledger with all `cap` handles `closed` and `0` requests. -/
def HostLedger.init (cap : Nat) : HostLedger where
  tokens    := ⟨cap, fun _ => .closed⟩
  submitted := 0
  completed := 0
  cancelled := 0

theorem host_init_inv (cap : Nat) : HostLedgerInv (HostLedger.init cap) := by
  refine ⟨host_counts_sum _, ?_⟩
  unfold HostLedger.init HostLedger.countPending TokenLedger.count
  dsimp only
  rw [countWhere_false (fun _ => HostHandleState.closed) HostHandleState.isPending (fun _ => rfl) cap]

/-- General-purpose host I/O handle operations (Socket / File / HTTP). -/
inductive HostOp where
  | openHandle   (h : Nat)
  | submitIO     (h : Nat) (reqId opTag arg : Nat)
  | completeIO   (h : Nat) (reqId status val : Nat)
  | cancelIO     (h : Nat)
  | consumeReady (h : Nat)
  | closeOpen    (h : Nat)
  deriving DecidableEq, Repr

/-- Valid single-step Host I/O transitions with explicit cancellation accounting. -/
inductive HostStep : HostOp → HostLedger → HostLedger → List IoEvent → Prop where
  | openHandle {hl : HostLedger} {h : Nat} :
      h < hl.tokens.cap →
      hl.tokens.state h = .closed →
      HostStep (.openHandle h) hl
        { hl with tokens := hl.tokens.transition h .openIdle } []
  | submitIO {hl : HostLedger} {h reqId opTag arg : Nat} :
      h < hl.tokens.cap →
      hl.tokens.state h = .openIdle →
      HostStep (.submitIO h reqId opTag arg) hl
        { hl with
            tokens := hl.tokens.transition h (.pendingIO reqId)
            submitted := hl.submitted + 1 }
        [.hostReq h opTag arg]
  | completeIO {hl : HostLedger} {h reqId status val : Nat} :
      h < hl.tokens.cap →
      hl.tokens.state h = .pendingIO reqId →
      HostStep (.completeIO h reqId status val) hl
        { hl with
            tokens := hl.tokens.transition h (.ready reqId status)
            completed := hl.completed + 1 }
        [.hostResp h status val]
  | cancelIO {hl : HostLedger} {h reqId : Nat} :
      h < hl.tokens.cap →
      hl.tokens.state h = .pendingIO reqId →
      HostStep (.cancelIO h) hl
        { hl with
            tokens := hl.tokens.transition h .closed
            cancelled := hl.cancelled + 1 } []
  | consumeReady {hl : HostLedger} {h reqId status : Nat} :
      h < hl.tokens.cap →
      hl.tokens.state h = .ready reqId status →
      HostStep (.consumeReady h) hl
        { hl with tokens := hl.tokens.transition h .closed } []
  | closeOpen {hl : HostLedger} {h : Nat} :
      h < hl.tokens.cap →
      hl.tokens.state h = .openIdle →
      HostStep (.closeOpen h) hl
        { hl with tokens := hl.tokens.transition h .closed } []

/-- Multi-step Host I/O handle trace. -/
inductive HostTrace : List HostOp → HostLedger → HostLedger → List IoEvent → Prop where
  | nil {hl : HostLedger} : HostTrace [] hl hl []
  | cons {op ops} {hl0 hl1 hl2 : HostLedger} {tr1 tr2 : List IoEvent} :
      HostStep op hl0 hl1 tr1 →
      HostTrace ops hl1 hl2 tr2 →
      HostTrace (op :: ops) hl0 hl2 (tr1 ++ tr2)

/-- **General-Purpose Host I/O Handle Lifecycle Soundness (`host_handle_lifecycle_sound`):**
    Every valid host handle transition preserves handle conservation AND exact I/O
    request/completion/cancellation accounting (`completed + cancelled + pending = submitted`). -/
theorem host_handle_lifecycle_sound {op : HostOp} {hl hl' : HostLedger} {tr : List IoEvent}
    (hInv : HostLedgerInv hl)
    (hStep : HostStep op hl hl' tr) :
    HostLedgerInv hl' := by
  have hBal := hInv.ioBalance
  cases hStep with
  | @openHandle _ h hLt hSt =>
      refine ⟨host_counts_sum _, ?_⟩
      have hDelta := (token_ledger_conservation hl.tokens h .openIdle hLt HostHandleState.isPending).1
      rw [hSt] at hDelta
      simp only [HostHandleState.isPending, Bool.false_eq_true, ite_false] at hDelta
      unfold HostLedger.countPending at hBal ⊢
      dsimp only
      omega
  | @submitIO _ h reqId _ _ hLt hSt =>
      refine ⟨host_counts_sum _, ?_⟩
      have hDelta := (token_ledger_conservation hl.tokens h (.pendingIO reqId) hLt HostHandleState.isPending).1
      rw [hSt] at hDelta
      simp only [HostHandleState.isPending, Bool.false_eq_true, ite_false, ite_true] at hDelta
      unfold HostLedger.countPending at hBal ⊢
      dsimp only
      omega
  | @completeIO _ h reqId status _ hLt hSt =>
      refine ⟨host_counts_sum _, ?_⟩
      have hDelta := (token_ledger_conservation hl.tokens h (.ready reqId status) hLt HostHandleState.isPending).1
      rw [hSt] at hDelta
      simp only [HostHandleState.isPending, Bool.false_eq_true, ite_false, ite_true] at hDelta
      unfold HostLedger.countPending at hBal ⊢
      dsimp only
      omega
  | @cancelIO _ h _ hLt hSt =>
      refine ⟨host_counts_sum _, ?_⟩
      have hDelta := (token_ledger_conservation hl.tokens h .closed hLt HostHandleState.isPending).1
      rw [hSt] at hDelta
      simp only [HostHandleState.isPending, Bool.false_eq_true, ite_false, ite_true] at hDelta
      unfold HostLedger.countPending at hBal ⊢
      dsimp only
      omega
  | @consumeReady _ h _ _ hLt hSt =>
      refine ⟨host_counts_sum _, ?_⟩
      have hDelta := (token_ledger_conservation hl.tokens h .closed hLt HostHandleState.isPending).1
      rw [hSt] at hDelta
      simp only [HostHandleState.isPending, Bool.false_eq_true, ite_false] at hDelta
      unfold HostLedger.countPending at hBal ⊢
      dsimp only
      omega
  | @closeOpen _ h hLt hSt =>
      refine ⟨host_counts_sum _, ?_⟩
      have hDelta := (token_ledger_conservation hl.tokens h .closed hLt HostHandleState.isPending).1
      rw [hSt] at hDelta
      simp only [HostHandleState.isPending, Bool.false_eq_true, ite_false] at hDelta
      unfold HostLedger.countPending at hBal ⊢
      dsimp only
      omega

/-- Multi-step Host I/O handle lifecycle soundness over arbitrary finite traces. -/
theorem host_trace_lifecycle_sound {ops : List HostOp} {hl hl' : HostLedger} {tr : List IoEvent}
    (hInv : HostLedgerInv hl)
    (hTr : HostTrace ops hl hl' tr) :
    HostLedgerInv hl' := by
  induction hTr with
  | nil => exact hInv
  | cons hStep _ ih => exact ih (host_handle_lifecycle_sound hInv hStep)

/-- Predicate identifying Host I/O operations that use an active (non-closed) handle. -/
def HostOp.usesHandle (h : Nat) : HostOp → Prop
  | .submitIO h' _ _ _   => h' = h
  | .completeIO h' _ _ _ => h' = h
  | .cancelIO h'         => h' = h
  | .consumeReady h'     => h' = h
  | .closeOpen h'        => h' = h
  | .openHandle _        => False

/-- **Fail-Closed Negative Control (`use_after_close_refuted`):**
    Any attempt to submit, complete, cancel, consume, or re-close a `closed` host
    I/O handle is mathematically refuted. -/
theorem use_after_close_refuted {hl : HostLedger} {h : Nat} {op : HostOp}
    (hClosed : hl.tokens.state h = .closed)
    (hUses : op.usesHandle h) :
    ¬ ∃ hl' tr, HostStep op hl hl' tr := by
  rintro ⟨hl', tr, hStep⟩
  cases hStep with
  | openHandle _ _ => exact hUses
  | submitIO _ hSt =>
      simp only [HostOp.usesHandle] at hUses
      subst hUses; rw [hClosed] at hSt; cases hSt
  | completeIO _ hSt =>
      simp only [HostOp.usesHandle] at hUses
      subst hUses; rw [hClosed] at hSt; cases hSt
  | cancelIO _ hSt =>
      simp only [HostOp.usesHandle] at hUses
      subst hUses; rw [hClosed] at hSt; cases hSt
  | consumeReady _ hSt =>
      simp only [HostOp.usesHandle] at hUses
      subst hUses; rw [hClosed] at hSt; cases hSt
  | closeOpen _ hSt =>
      simp only [HostOp.usesHandle] at hUses
      subst hUses; rw [hClosed] at hSt; cases hSt

/-! ============================================================================
    SECTION 3: Total `step(State, Event)` Reactive Services (Theory #6A)
    ============================================================================ -/

/-- A total, bounded-step reactive service (zero `Diverges` needed in the core):
    each finite `step` consumes one event and returns `(nextState, emittedEvents, cost)`. -/
structure ReactiveService (S E : Type) where
  step   : S → E → S × List IoEvent × Nat
  budget : Nat

/-- Run a reactive service over an arbitrary finite event stream. -/
def ReactiveService.runStream {S E : Type} (svc : ReactiveService S E) :
    S → List E → S × List IoEvent × Nat
  | s, [] => (s, [], 0)
  | s, ev :: evs =>
      let res1 := svc.step s ev
      let res2 := svc.runStream res1.1 evs
      (res2.1, res1.2.1 ++ res2.2.1, res1.2.2 + res2.2.2)

/-- **Total `step` Inductive Service Theorem (`service_trace_invariant`):**
    If every finite `step(s, ev)` preserves invariant `Inv` and returns within step
    budget `B`, then running over ANY arbitrary finite stream `evs` preserves `Inv`
    and completes within total step budget `evs.length * B`. -/
theorem service_trace_invariant {S E : Type} (svc : ReactiveService S E)
    (Inv : S → Prop)
    (hStepInv : ∀ s ev, Inv s → Inv (svc.step s ev).1)
    (hStepBudget : ∀ s ev, Inv s → (svc.step s ev).2.2 ≤ svc.budget) :
    ∀ (evs : List E) (s0 : S), Inv s0 →
      Inv (svc.runStream s0 evs).1 ∧
      (svc.runStream s0 evs).2.2 ≤ evs.length * svc.budget
  | [], s0, hInit => ⟨hInit, by simp [ReactiveService.runStream]⟩
  | ev :: evs, s0, hInit => by
      simp only [ReactiveService.runStream, List.length_cons]
      have hInv1 : Inv (svc.step s0 ev).1 := hStepInv s0 ev hInit
      have hCost1 : (svc.step s0 ev).2.2 ≤ svc.budget := hStepBudget s0 ev hInit
      have ih := service_trace_invariant svc Inv hStepInv hStepBudget evs (svc.step s0 ev).1 hInv1
      refine ⟨ih.1, ?_⟩
      calc
        (svc.step s0 ev).2.2 + (svc.runStream (svc.step s0 ev).1 evs).2.2
            ≤ svc.budget + evs.length * svc.budget := Nat.add_le_add hCost1 ih.2
        _ = (evs.length + 1) * svc.budget := by rw [Nat.succ_mul, Nat.add_comm]

/-- Stream concatenation homomorphically composes `ReactiveService.runStream`. -/
theorem service_stream_append {S E : Type} (svc : ReactiveService S E) :
    ∀ (evs1 evs2 : List E) (s0 : S),
      svc.runStream s0 (evs1 ++ evs2) =
        let r1 := svc.runStream s0 evs1
        let r2 := svc.runStream r1.1 evs2
        (r2.1, r1.2.1 ++ r2.2.1, r1.2.2 + r2.2.2)
  | [], evs2, s0 => by simp [ReactiveService.runStream]
  | ev :: evs1, evs2, s0 => by
      simp only [List.cons_append, ReactiveService.runStream]
      rw [service_stream_append svc evs1 evs2 (svc.step s0 ev).1]
      simp [List.append_assoc, Nat.add_assoc]

/-! ============================================================================
    SECTION 4: Share-Nothing Linear-Message Actors (Theory #6B)
    ============================================================================ -/

abbrev ActorId := Nat
abbrev BufId := Nat

/-- Linear exclusive ownership of a message buffer: either exclusively owned by one
    actor, queued in exactly one destination mailbox, or explicitly dropped/cancelled. -/
inductive BufOwner where
  | actor     (aid : ActorId)
  | inMailbox (dst : ActorId)
  | dropped
  deriving DecidableEq, Repr

/-- Share-nothing linear-message actor system with bounded mailboxes and explicit
    sent / delivered / dropped accounting. -/
structure ActorSystem where
  numActors  : Nat
  numBufs    : Nat
  mailboxCap : Nat
  owner      : BufId → BufOwner
  mailboxes  : ActorId → List BufId
  bufMem     : BufId → Addr → UInt8
  sent       : Nat
  delivered  : Nat
  dropped    : Nat

/-- Total number of in-flight messages across mailboxes `0 .. n - 1`. -/
def sumMailboxLens (mb : ActorId → List BufId) : Nat → Nat
  | 0 => 0
  | n + 1 => sumMailboxLens mb n + (mb n).length

def ActorSystem.totalInFlight (sys : ActorSystem) : Nat :=
  sumMailboxLens sys.mailboxes sys.numActors

private theorem sumMailboxLens_congr {mb1 mb2 : ActorId → List BufId} :
    ∀ n, (∀ a, a < n → mb1 a = mb2 a) → sumMailboxLens mb1 n = sumMailboxLens mb2 n
  | 0, _ => rfl
  | n + 1, hEq => by
      simp only [sumMailboxLens]
      rw [sumMailboxLens_congr n (fun a ha => hEq a (Nat.lt_succ_of_lt ha)),
          hEq n (Nat.lt_succ_self n)]

private theorem sumMailboxLens_update (mb : ActorId → List BufId) (dst : ActorId)
    (newQ : List BufId) :
    ∀ n, dst < n →
      sumMailboxLens (fun a => if a = dst then newQ else mb a) n + (mb dst).length =
      sumMailboxLens mb n + newQ.length
  | 0, h => absurd h (Nat.not_lt_zero dst)
  | n + 1, h => by
      simp only [sumMailboxLens]
      by_cases hEq : n = dst
      · subst hEq
        have hSame :
            sumMailboxLens (fun a => if a = n then newQ else mb a) n = sumMailboxLens mb n :=
          sumMailboxLens_congr n (fun a ha => by simp [Nat.ne_of_lt ha])
        simp only [ite_true, hSame]
        omega
      · have hLt : dst < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hEq)
        have ih := sumMailboxLens_update mb dst newQ n hLt
        simp only [hEq, ite_false]
        omega

/-- Global invariant for share-nothing linear-message actors. -/
structure ActorSystemInv (sys : ActorSystem) : Prop where
  bounded    : ∀ a, a < sys.numActors → (sys.mailboxes a).length ≤ sys.mailboxCap
  validActor : ∀ a, a ≥ sys.numActors → sys.mailboxes a = []
  validBuf   : ∀ a b, b ∈ sys.mailboxes a → b < sys.numBufs
  ownerSync  : ∀ b, b < sys.numBufs → ∀ a, b ∈ sys.mailboxes a ↔ sys.owner b = .inMailbox a
  noDup      : ∀ a, (sys.mailboxes a).Nodup
  accounting : sys.delivered + sys.totalInFlight + sys.dropped = sys.sent

/-- Operations on the share-nothing linear-message actor system. -/
inductive ActorOp where
  | mutateOwned          (aid : ActorId) (bufId : BufId) (off : Addr) (val : UInt8)
  | sendBuf              (src dst : ActorId) (bufId : BufId)
  | sendBackpressureDrop (src dst : ActorId) (bufId : BufId)
  | recvBuf              (dst : ActorId) (bufId : BufId)
  | cancelQueued         (dst : ActorId) (bufId : BufId)
  deriving DecidableEq, Repr

/-- Valid single-step transitions of the share-nothing linear actor system. -/
inductive ActorStep : ActorOp → ActorSystem → ActorSystem → List IoEvent → Prop where
  | mutateOwned {sys : ActorSystem} {aid : ActorId} {bufId : BufId} {off : Addr} {val : UInt8} :
      aid < sys.numActors →
      bufId < sys.numBufs →
      sys.owner bufId = .actor aid →
      ActorStep (.mutateOwned aid bufId off val) sys
        { sys with
            bufMem := fun b x => if b = bufId ∧ x = off then val else sys.bufMem b x } []
  | sendBuf {sys : ActorSystem} {src dst : ActorId} {bufId : BufId} :
      src < sys.numActors →
      dst < sys.numActors →
      bufId < sys.numBufs →
      sys.owner bufId = .actor src →
      (sys.mailboxes dst).length < sys.mailboxCap →
      ActorStep (.sendBuf src dst bufId) sys
        { sys with
            owner     := fun b => if b = bufId then .inMailbox dst else sys.owner b
            mailboxes := fun a => if a = dst then sys.mailboxes dst ++ [bufId] else sys.mailboxes a
            sent      := sys.sent + 1 }
        [.actorSend src dst bufId]
  | sendBackpressureDrop {sys : ActorSystem} {src dst : ActorId} {bufId : BufId} :
      src < sys.numActors →
      dst < sys.numActors →
      bufId < sys.numBufs →
      sys.owner bufId = .actor src →
      (sys.mailboxes dst).length = sys.mailboxCap →
      ActorStep (.sendBackpressureDrop src dst bufId) sys
        { sys with
            owner   := fun b => if b = bufId then .dropped else sys.owner b
            sent    := sys.sent + 1
            dropped := sys.dropped + 1 }
        [.actorSend src dst bufId]
  | recvBuf {sys : ActorSystem} {dst : ActorId} {bufId : BufId} {rest : List BufId} :
      dst < sys.numActors →
      sys.mailboxes dst = bufId :: rest →
      ActorStep (.recvBuf dst bufId) sys
        { sys with
            owner     := fun b => if b = bufId then .actor dst else sys.owner b
            mailboxes := fun a => if a = dst then rest else sys.mailboxes a
            delivered := sys.delivered + 1 }
        [.actorRecv dst bufId]
  | cancelQueued {sys : ActorSystem} {dst : ActorId} {bufId : BufId} {rest : List BufId} :
      dst < sys.numActors →
      sys.mailboxes dst = bufId :: rest →
      ActorStep (.cancelQueued dst bufId) sys
        { sys with
            owner     := fun b => if b = bufId then .dropped else sys.owner b
            mailboxes := fun a => if a = dst then rest else sys.mailboxes a
            dropped   := sys.dropped + 1 } []

/-- Multi-step linear-actor trace. -/
inductive ActorTrace : List ActorOp → ActorSystem → ActorSystem → List IoEvent → Prop where
  | nil {sys : ActorSystem} : ActorTrace [] sys sys []
  | cons {op ops} {s0 s1 s2 : ActorSystem} {tr1 tr2 : List IoEvent} :
      ActorStep op s0 s1 tr1 →
      ActorTrace ops s1 s2 tr2 →
      ActorTrace (op :: ops) s0 s2 (tr1 ++ tr2)

/-- **Ownership Transfer Soundness (`owner_transfer_sound`):**
    1. Sending a linear buffer transfers exclusive ownership out of the sender into the
       destination mailbox (sender no longer owns `bufId`; all other buffers unchanged).
    2. Receiving a linear buffer transfers exclusive ownership to `dst` (no other actor
       `a ≠ dst` owns `bufId`). -/
theorem owner_transfer_sound :
    (∀ {sys sys' : ActorSystem} {src dst : ActorId} {bufId : BufId} {tr : List IoEvent},
      ActorStep (.sendBuf src dst bufId) sys sys' tr →
      sys'.owner bufId = .inMailbox dst ∧
      sys'.owner bufId ≠ .actor src ∧
      (∀ b, b ≠ bufId → sys'.owner b = sys.owner b)) ∧
    (∀ {sys sys' : ActorSystem} {dst : ActorId} {bufId : BufId} {tr : List IoEvent},
      ActorStep (.recvBuf dst bufId) sys sys' tr →
      sys'.owner bufId = .actor dst ∧
      (∀ a, a ≠ dst → sys'.owner bufId ≠ .actor a) ∧
      (∀ b, b ≠ bufId → sys'.owner b = sys.owner b)) := by
  refine ⟨?_, ?_⟩
  · intro sys sys' src dst bufId tr hStep
    cases hStep with
    | sendBuf _ _ _ _ _ =>
        refine ⟨by simp, by simp, ?_⟩
        intro b hb
        simp [hb]
  · intro sys sys' dst bufId tr hStep
    cases hStep with
    | recvBuf _ _ =>
        refine ⟨by simp, ?_, ?_⟩
        · intro a ha hEq
          simp only [ite_true] at hEq
          cases hEq
          exact ha rfl
        · intro b hb
          simp [hb]

private theorem nodup_append_singleton {α : Type} {l : List α} {x : α}
    (hNd : l.Nodup) (hNotIn : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      rw [List.nodup_cons] at hNd
      have hNotInTl : x ∉ tl := fun hx => hNotIn (List.Mem.tail hd hx)
      have hNe : hd ≠ x := fun hEq => hNotIn (hEq ▸ List.Mem.head tl)
      rw [List.cons_append, List.nodup_cons]
      refine ⟨?_, ih hNd.2 hNotInTl⟩
      intro hMem
      rw [List.mem_append, List.mem_singleton] at hMem
      cases hMem with
      | inl hIn => exact hNd.1 hIn
      | inr hEq => exact hNe hEq

/-- **Mailbox Backpressure & Accounting Conservation (`mailbox_conservation`):**
    Every valid linear-actor transition preserves bounded mailbox capacity (`≤ mailboxCap`),
    ownership/mailbox synchronization, mailbox uniqueness, and exact conservation
    `delivered + totalInFlight + dropped = sent`. -/
theorem mailbox_conservation {op : ActorOp} {sys sys' : ActorSystem} {tr : List IoEvent}
    (hInv : ActorSystemInv sys)
    (hStep : ActorStep op sys sys' tr) :
    ActorSystemInv sys' := by
  cases hStep with
  | mutateOwned _ _ _ =>
      exact ⟨hInv.bounded, hInv.validActor, hInv.validBuf, hInv.ownerSync, hInv.noDup, hInv.accounting⟩
  | @sendBuf _ src dst bufId hSrc hDst hBuf hOwn hCap =>
      have hNotInAny : ∀ a, bufId ∉ sys.mailboxes a := by
        intro a hMem
        have hO := (hInv.ownerSync bufId hBuf a).mp hMem
        rw [hOwn] at hO
        cases hO
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        dsimp only at ha ⊢
        by_cases hEq : a = dst
        · subst hEq; simp only [ite_true, List.length_append, List.length_singleton]; omega
        · simp only [hEq, ite_false]; exact hInv.bounded a ha
      · intro a ha
        dsimp only at ha ⊢
        have hNe : a ≠ dst := fun h => absurd (h ▸ hDst) (Nat.not_lt.mpr ha)
        simp only [hNe, ite_false]
        exact hInv.validActor a ha
      · intro a b hb
        dsimp only at hb ⊢
        by_cases hEq : a = dst
        · subst hEq
          simp only [ite_true, List.mem_append, List.mem_singleton] at hb
          cases hb with
          | inl hIn => exact hInv.validBuf a b hIn
          | inr hB => subst hB; exact hBuf
        · simp only [hEq, ite_false] at hb
          exact hInv.validBuf a b hb
      · intro b hb a
        dsimp only at hb ⊢
        by_cases hB : b = bufId
        · subst hB
          by_cases hA : a = dst
          · subst hA; simp
          · simp [hA, Ne.symm hA, hNotInAny a]
        · by_cases hA : a = dst
          · subst hA
            simp only [ite_true, hB, ite_false, List.mem_append, List.mem_singleton, or_false]
            exact hInv.ownerSync b hb a
          · simp only [hA, hB, ite_false]
            exact hInv.ownerSync b hb a
      · intro a
        dsimp only
        by_cases hA : a = dst
        · subst hA
          simp only [ite_true]
          exact nodup_append_singleton (hInv.noDup a) (hNotInAny a)
        · simp only [hA, ite_false]
          exact hInv.noDup a
      · unfold ActorSystem.totalInFlight
        dsimp only
        have hUpd := sumMailboxLens_update sys.mailboxes dst (sys.mailboxes dst ++ [bufId])
          sys.numActors hDst
        simp only [List.length_append, List.length_singleton] at hUpd
        have hAcc := hInv.accounting
        unfold ActorSystem.totalInFlight at hAcc
        omega
  | @sendBackpressureDrop _ src dst bufId hSrc hDst hBuf hOwn _ =>
      have hNotInAny : ∀ a, bufId ∉ sys.mailboxes a := by
        intro a hMem
        have hO := (hInv.ownerSync bufId hBuf a).mp hMem
        rw [hOwn] at hO
        cases hO
      refine ⟨hInv.bounded, hInv.validActor, hInv.validBuf, ?_, hInv.noDup, ?_⟩
      · intro b hb a
        dsimp only at hb ⊢
        by_cases hB : b = bufId
        · subst hB; simp [hNotInAny a]
        · simp only [hB, ite_false]
          exact hInv.ownerSync b hb a
      · have hAcc := hInv.accounting
        unfold ActorSystem.totalInFlight at hAcc ⊢
        dsimp only
        omega
  | @recvBuf _ dst bufId rest hDst hMb =>
      have hBufIn : bufId ∈ sys.mailboxes dst := by rw [hMb]; exact List.Mem.head rest
      have hBufLt : bufId < sys.numBufs := hInv.validBuf dst bufId hBufIn
      have hNdDst : (bufId :: rest).Nodup := by rw [← hMb]; exact hInv.noDup dst
      rw [List.nodup_cons] at hNdDst
      have hNotInOther : ∀ a, a ≠ dst → bufId ∉ sys.mailboxes a := by
        intro a hNe hMem
        have h1 := (hInv.ownerSync bufId hBufLt dst).mp hBufIn
        have h2 := (hInv.ownerSync bufId hBufLt a).mp hMem
        rw [h1] at h2
        cases h2
        exact hNe rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        dsimp only at ha ⊢
        by_cases hEq : a = dst
        · subst hEq
          have hBnd := hInv.bounded a ha
          rw [hMb, List.length_cons] at hBnd
          simp only [ite_true]
          omega
        · simp only [hEq, ite_false]
          exact hInv.bounded a ha
      · intro a ha
        dsimp only at ha ⊢
        have hNe : a ≠ dst := fun h => absurd (h ▸ hDst) (Nat.not_lt.mpr ha)
        simp only [hNe, ite_false]
        exact hInv.validActor a ha
      · intro a b hb
        dsimp only at hb ⊢
        by_cases hEq : a = dst
        · subst hEq
          simp only [ite_true] at hb
          exact hInv.validBuf a b (by rw [hMb]; exact List.Mem.tail bufId hb)
        · simp only [hEq, ite_false] at hb
          exact hInv.validBuf a b hb
      · intro b hb a
        dsimp only at hb ⊢
        by_cases hB : b = bufId
        · subst hB
          by_cases hA : a = dst
          · subst hA; simp [hNdDst.1]
          · simp [hA, hNotInOther a hA]
        · by_cases hA : a = dst
          · subst hA
            simp only [ite_true, hB, ite_false]
            have hOrig := hInv.ownerSync b hb a
            rw [hMb, List.mem_cons] at hOrig
            constructor
            · intro hIn; exact hOrig.mp (Or.inr hIn)
            · intro hO
              cases hOrig.mpr hO with
              | inl hEq => exact absurd hEq hB
              | inr hIn => exact hIn
          · simp only [hA, hB, ite_false]
            exact hInv.ownerSync b hb a
      · intro a
        dsimp only
        by_cases hA : a = dst
        · subst hA; simp only [ite_true]; exact hNdDst.2
        · simp only [hA, ite_false]; exact hInv.noDup a
      · unfold ActorSystem.totalInFlight
        dsimp only
        have hUpd := sumMailboxLens_update sys.mailboxes dst rest sys.numActors hDst
        rw [hMb, List.length_cons] at hUpd
        have hAcc := hInv.accounting
        unfold ActorSystem.totalInFlight at hAcc
        omega
  | @cancelQueued _ dst bufId rest hDst hMb =>
      have hBufIn : bufId ∈ sys.mailboxes dst := by rw [hMb]; exact List.Mem.head rest
      have hBufLt : bufId < sys.numBufs := hInv.validBuf dst bufId hBufIn
      have hNdDst : (bufId :: rest).Nodup := by rw [← hMb]; exact hInv.noDup dst
      rw [List.nodup_cons] at hNdDst
      have hNotInOther : ∀ a, a ≠ dst → bufId ∉ sys.mailboxes a := by
        intro a hNe hMem
        have h1 := (hInv.ownerSync bufId hBufLt dst).mp hBufIn
        have h2 := (hInv.ownerSync bufId hBufLt a).mp hMem
        rw [h1] at h2
        cases h2
        exact hNe rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        dsimp only at ha ⊢
        by_cases hEq : a = dst
        · subst hEq
          have hBnd := hInv.bounded a ha
          rw [hMb, List.length_cons] at hBnd
          simp only [ite_true]
          omega
        · simp only [hEq, ite_false]
          exact hInv.bounded a ha
      · intro a ha
        dsimp only at ha ⊢
        have hNe : a ≠ dst := fun h => absurd (h ▸ hDst) (Nat.not_lt.mpr ha)
        simp only [hNe, ite_false]
        exact hInv.validActor a ha
      · intro a b hb
        dsimp only at hb ⊢
        by_cases hEq : a = dst
        · subst hEq
          simp only [ite_true] at hb
          exact hInv.validBuf a b (by rw [hMb]; exact List.Mem.tail bufId hb)
        · simp only [hEq, ite_false] at hb
          exact hInv.validBuf a b hb
      · intro b hb a
        dsimp only at hb ⊢
        by_cases hB : b = bufId
        · subst hB
          by_cases hA : a = dst
          · subst hA; simp [hNdDst.1]
          · simp [hA, hNotInOther a hA]
        · by_cases hA : a = dst
          · subst hA
            simp only [ite_true, hB, ite_false]
            have hOrig := hInv.ownerSync b hb a
            rw [hMb, List.mem_cons] at hOrig
            constructor
            · intro hIn; exact hOrig.mp (Or.inr hIn)
            · intro hO
              cases hOrig.mpr hO with
              | inl hEq => exact absurd hEq hB
              | inr hIn => exact hIn
          · simp only [hA, hB, ite_false]
            exact hInv.ownerSync b hb a
      · intro a
        dsimp only
        by_cases hA : a = dst
        · subst hA; simp only [ite_true]; exact hNdDst.2
        · simp only [hA, ite_false]; exact hInv.noDup a
      · unfold ActorSystem.totalInFlight
        dsimp only
        have hUpd := sumMailboxLens_update sys.mailboxes dst rest sys.numActors hDst
        rw [hMb, List.length_cons] at hUpd
        have hAcc := hInv.accounting
        unfold ActorSystem.totalInFlight at hAcc
        omega

/-- Multi-step linear-actor conservation over arbitrary traces. -/
theorem actor_trace_conservation {ops : List ActorOp} {s0 s1 : ActorSystem} {tr : List IoEvent}
    (hInv : ActorSystemInv s0)
    (hTr : ActorTrace ops s0 s1 tr) :
    ActorSystemInv s1 := by
  induction hTr with
  | nil => exact hInv
  | cons hStep _ ih => exact ih (mailbox_conservation hInv hStep)

/-- **Race-Freedom by Construction (`actor_race_freedom`):**
    No two distinct actors `a1 ≠ a2` can simultaneously hold mutation permission on
    the same linear buffer `bufId`. -/
theorem actor_race_freedom {sys : ActorSystem} {a1 a2 : ActorId} {bufId : BufId}
    {off1 off2 : Addr} {v1 v2 : UInt8}
    (hNe : a1 ≠ a2)
    (h1 : ∃ s1 tr1, ActorStep (.mutateOwned a1 bufId off1 v1) sys s1 tr1)
    (h2 : ∃ s2 tr2, ActorStep (.mutateOwned a2 bufId off2 v2) sys s2 tr2) :
    False := by
  rcases h1 with ⟨_, _, hSt1⟩
  rcases h2 with ⟨_, _, hSt2⟩
  cases hSt1 with
  | mutateOwned _ _ hOwn1 =>
      cases hSt2 with
      | mutateOwned _ _ hOwn2 =>
          rw [hOwn1] at hOwn2
          cases hOwn2
          exact hNe rfl

/-- **Fail-Closed Negative Control (`use_after_send_refuted`):**
    After actor `src` sends linear buffer `bufId` to `dst`, ANY post-send mutation
    attempt by `src` on `bufId` is mathematically refuted. -/
theorem use_after_send_refuted {sys sys' : ActorSystem} {src dst : ActorId} {bufId : BufId}
    {off : Addr} {val : UInt8} {tr : List IoEvent}
    (hSend : ActorStep (.sendBuf src dst bufId) sys sys' tr) :
    ¬ ∃ sys'' tr', ActorStep (.mutateOwned src bufId off val) sys' sys'' tr' := by
  have hLost := (owner_transfer_sound.1 hSend).2.1
  rintro ⟨sys'', tr', hMut⟩
  cases hMut with
  | mutateOwned _ _ hOwn =>
      exact hLost hOwn

/-- A buggy silent-drop operation that pops a message from `dst`'s mailbox without
    recording it in `delivered` or `dropped`. -/
def buggySilentDrop (sys : ActorSystem) (dst : ActorId) (rest : List BufId) : ActorSystem :=
  { sys with mailboxes := fun a => if a = dst then rest else sys.mailboxes a }

/-- **Fail-Closed Negative Control (`mailbox_leak_refuted`):**
    Silently dropping a queued mailbox message without explicit drop/cancel accounting
    strictly violates `ActorSystemInv` (accounting conservation fails). -/
theorem mailbox_leak_refuted {sys : ActorSystem} {dst : ActorId} {bufId : BufId} {rest : List BufId}
    (hInv : ActorSystemInv sys)
    (hDst : dst < sys.numActors)
    (hMb : sys.mailboxes dst = bufId :: rest) :
    ¬ ActorSystemInv (buggySilentDrop sys dst rest) := by
  intro hBad
  have hAcc0 := hInv.accounting
  have hAcc1 := hBad.accounting
  unfold ActorSystem.totalInFlight at hAcc0 hAcc1
  unfold buggySilentDrop at hAcc1
  dsimp only at hAcc1
  have hUpd := sumMailboxLens_update sys.mailboxes dst rest sys.numActors hDst
  rw [hMb, List.length_cons] at hUpd
  omega

/-! ============================================================================
    SECTION 5: Disjoint `par_for` Determinism (Theory #6C)
    ============================================================================ -/

/-- Half-open byte span `[lo, hi)`. -/
structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Span.contains (sp : Span) (a : Addr) : Prop :=
  sp.lo ≤ a ∧ a < sp.hi

def Span.disjoint (s1 s2 : Span) : Prop :=
  ∀ a, s1.contains a → ¬ s2.contains a

/-- Decidable span disjointness checker (used by the compiler/verifier). -/
def Span.disjointBool (s1 s2 : Span) : Bool :=
  decide (s1.hi ≤ s1.lo ∨ s2.hi ≤ s2.lo ∨ s1.hi ≤ s2.lo ∨ s2.hi ≤ s1.lo)

theorem Span.disjointBool_sound {s1 s2 : Span} (h : s1.disjointBool s2 = true) :
    s1.disjoint s2 := by
  intro a h1 h2
  unfold Span.disjointBool at h
  rw [decide_eq_true_eq] at h
  rcases h1 with ⟨h1lo, h1hi⟩
  rcases h2 with ⟨h2lo, h2hi⟩
  have h1hi' : (a : Nat) < s1.hi := h1hi
  have h2hi' : (a : Nat) < s2.hi := h2hi
  rcases h with h | h | h | h
  · exact Nat.not_lt.mpr h (Nat.lt_of_le_of_lt h1lo h1hi')
  · exact Nat.not_lt.mpr h (Nat.lt_of_le_of_lt h2lo h2hi')
  · exact Nat.not_lt.mpr (Nat.le_trans h h2lo) h1hi'
  · exact Nat.not_lt.mpr (Nat.le_trans h h1lo) h2hi'

/-- Decidable pairwise disjointness checker for a list of write spans. -/
def checkPairwiseDisjointSpans : List Span → Bool
  | [] => true
  | s :: rest =>
      rest.all (fun s' => s.disjointBool s') && checkPairwiseDisjointSpans rest

/-- A `par_for` worker task with explicit read and write memory footprints. -/
structure ParTask where
  id             : Nat
  readFootprint  : Addr → Prop
  writeFootprint : Span
  run            : Mem → Mem
  writesOnly     : ∀ m a, ¬ writeFootprint.contains a → run m a = m a
  readsOnly      : ∀ m1 m2, (∀ a, readFootprint a → m1 a = m2 a) →
                     ∀ a, writeFootprint.contains a → run m1 a = run m2 a

/-- Bernstein disjointness condition between two parallel tasks:
    no write-write overlap, no write-read overlap, no read-write overlap. -/
structure BernsteinDisjoint (t1 t2 : ParTask) : Prop where
  noWW : t1.writeFootprint.disjoint t2.writeFootprint
  noWR : ∀ a, t1.writeFootprint.contains a → ¬ t2.readFootprint a
  noRW : ∀ a, t2.writeFootprint.contains a → ¬ t1.readFootprint a

theorem BernsteinDisjoint.symm {t1 t2 : ParTask} (h : BernsteinDisjoint t1 t2) :
    BernsteinDisjoint t2 t1 where
  noWW := fun a h2 h1 => h.noWW a h1 h2
  noWR := h.noRW
  noRW := h.noWR

/-- Any two Bernstein-disjoint tasks commute bit-for-bit on all memory states. -/
theorem par_task_commute {t1 t2 : ParTask} (hDisj : BernsteinDisjoint t1 t2) (m : Mem) :
    t2.run (t1.run m) = t1.run (t2.run m) := by
  funext a
  by_cases hW1 : t1.writeFootprint.contains a
  · have hNotW2 : ¬ t2.writeFootprint.contains a := hDisj.noWW a hW1
    rw [t2.writesOnly (t1.run m) a hNotW2]
    symm
    apply t1.readsOnly (t2.run m) m _ a hW1
    intro x hx
    have hNotW2x : ¬ t2.writeFootprint.contains x := fun hW2x => hDisj.noRW x hW2x hx
    exact t2.writesOnly m x hNotW2x
  · by_cases hW2 : t2.writeFootprint.contains a
    · rw [t1.writesOnly (t2.run m) a hW1]
      apply t2.readsOnly (t1.run m) m _ a hW2
      intro x hx
      have hNotW1x : ¬ t1.writeFootprint.contains x := fun hW1x => hDisj.noWR x hW1x hx
      exact t1.writesOnly m x hNotW1x
    · rw [t2.writesOnly (t1.run m) a hW2, t1.writesOnly m a hW1,
          t1.writesOnly (t2.run m) a hW1, t2.writesOnly m a hW2]

/-- Execute a list of parallel tasks under a chosen sequential schedule. -/
def runSchedule : List ParTask → Mem → Mem
  | [], m => m
  | t :: ts, m => runSchedule ts (t.run m)

private theorem par_for_schedule_aux :
    ∀ {l1 l2 : List ParTask},
      List.Perm l1 l2 →
      List.Pairwise BernsteinDisjoint l1 →
      ∀ m : Mem, runSchedule l2 m = runSchedule l1 m
  | _, _, .nil, _, _ => rfl
  | _, _, .cons t hP, hDisj, m => by
      cases hDisj with
      | cons _ hTail =>
          exact par_for_schedule_aux hP hTail (t.run m)
  | _, _, .swap x y l, hDisj, m => by
      cases hDisj with
      | cons hY _ =>
          simp only [runSchedule]
          have hYX : BernsteinDisjoint y x := hY x (List.Mem.head l)
          rw [par_task_commute hYX m]
  | _, _, .trans h1 h2, hDisj, m => by
      have hDisjMid := pairwise_of_perm (fun _ _ h => h.symm) h1 hDisj
      exact (par_for_schedule_aux h2 hDisjMid m).trans (par_for_schedule_aux h1 hDisj m)

/-- **Disjoint `par_for` Determinism (`par_for_schedule_independent`):**
    Running ANY permutation `perm` of a list of pairwise Bernstein-disjoint tasks
    produces bit-for-bit identical final memory. -/
theorem par_for_schedule_independent {tasks perm : List ParTask}
    (hDisj : List.Pairwise BernsteinDisjoint tasks)
    (hPerm : List.Perm perm tasks) :
    ∀ m : Mem, runSchedule perm m = runSchedule tasks m :=
  par_for_schedule_aux hPerm.symm hDisj

/-- Concrete overlapping span pair `[0, 8)` and `[4, 12)` used in the negative control. -/
def overlapSpanA : Span := ⟨0, 8⟩
def overlapSpanB : Span := ⟨4, 12⟩

/-- Concrete task writing `0xAA` over `[0, 8)`. -/
def overlapTaskA : ParTask where
  id             := 1
  readFootprint  := fun _ => False
  writeFootprint := overlapSpanA
  run            := fun m a => if overlapSpanA.lo ≤ a ∧ a < overlapSpanA.hi then 0xAA else m a
  writesOnly     := fun _ _ hNot => ite_eq_right (fun h => absurd h hNot)
  readsOnly      := fun _ _ _ _ hIn => by
    have h1 : overlapSpanA.lo ≤ _ ∧ _ < overlapSpanA.hi := hIn
    simp only [h1, and_self, ite_true]

/-- Concrete task writing `0xBB` over `[4, 12)`. -/
def overlapTaskB : ParTask where
  id             := 2
  readFootprint  := fun _ => False
  writeFootprint := overlapSpanB
  run            := fun m a => if overlapSpanB.lo ≤ a ∧ a < overlapSpanB.hi then 0xBB else m a
  writesOnly     := fun _ _ hNot => ite_eq_right (fun h => absurd h hNot)
  readsOnly      := fun _ _ _ _ hIn => by
    have h1 : overlapSpanB.lo ≤ _ ∧ _ < overlapSpanB.hi := hIn
    simp only [h1, and_self, ite_true]

/-- **Fail-Closed Negative Control (`overlapping_par_for_rejected`):**
    Overlapping write spans `[0, 8)` and `[4, 12)` are rejected by
    `checkPairwiseDisjointSpans`, violate `BernsteinDisjoint`, AND concretely witness
    schedule-dependent final memory (`0xBB ≠ 0xAA` at address `4`). -/
theorem overlapping_par_for_rejected :
    checkPairwiseDisjointSpans [overlapSpanA, overlapSpanB] = false ∧
    ¬ BernsteinDisjoint overlapTaskA overlapTaskB ∧
    runSchedule [overlapTaskA, overlapTaskB] (fun _ => 0) 4 ≠
    runSchedule [overlapTaskB, overlapTaskA] (fun _ => 0) 4 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hB
    have h4A : overlapSpanA.contains 4 := ⟨by decide, by decide⟩
    have h4B : overlapSpanB.contains 4 := ⟨by decide, by decide⟩
    exact hB.noWW 4 h4A h4B
  · decide

/-! ============================================================================
    SECTION 6: Region-Linear Interaction-Net Active-Pair Confluence Bridge
    ============================================================================ -/

/-- A region-indexed linear interaction-net agent.
    Every writable buffer span is owned linearly — NO implicit `DUP` on writable
    buffers! -/
structure RegionAgent where
  agentId        : Nat
  label          : Nat
  readFootprint  : Addr → Prop
  writeFootprint : Span

/-- Linear region exclusivity invariant on an interaction net's live agent map:
    no two distinct live agents may hold overlapping writable buffer spans. -/
def RegionNetLinear (agents : Nat → Option RegionAgent) : Prop :=
  ∀ id1 id2 ag1 ag2,
    id1 ≠ id2 →
    agents id1 = some ag1 →
    agents id2 = some ag2 →
    ag1.writeFootprint.disjoint ag2.writeFootprint

/-- **Fail-Closed Negative Control (`dup_writable_region_refuted`):**
    Duplicating an interaction-net agent that owns a non-empty writable buffer span
    into two distinct live agents (`id1 ≠ id2`) violates `RegionNetLinear` (enforcing
    Fable's exact narrowed condition: NO implicit `DUP` on writable buffers!). -/
theorem dup_writable_region_refuted {ag : RegionAgent} {id1 id2 : Nat}
    (hNe : id1 ≠ id2)
    (hNonEmpty : ag.writeFootprint.lo < ag.writeFootprint.hi) :
    ¬ RegionNetLinear (fun id => if id = id1 ∨ id = id2 then some ag else none) := by
  intro hLin
  have h1 : (fun id => if id = id1 ∨ id = id2 then some ag else none) id1 = some ag := by simp
  have h2 : (fun id => if id = id1 ∨ id = id2 then some ag else none) id2 = some ag := by simp
  have hDisj := hLin id1 id2 ag ag hNe h1 h2
  have hLo : ag.writeFootprint.contains ag.writeFootprint.lo := ⟨Nat.le_refl _, hNonEmpty⟩
  exact hDisj ag.writeFootprint.lo hLo hLo

/-- A region-linear interaction-net active pair connecting two linear agents on their
    principal ports, with explicit memory footprint, contractum agents, and work cost. -/
structure RegionActivePair where
  pairId         : Nat
  leftId         : Nat
  rightId        : Nat
  readFootprint  : Addr → Prop
  writeFootprint : Span
  workCost       : Nat
  memStep        : Mem → Mem
  writesOnly     : ∀ m a, ¬ writeFootprint.contains a → memStep m a = m a
  readsOnly      : ∀ m1 m2, (∀ a, readFootprint a → m1 a = m2 a) →
                     ∀ a, writeFootprint.contains a → memStep m1 a = memStep m2 a
  contractum     : List RegionAgent

/-- Set of agent IDs touched (consumed or allocated) by firing an active pair. -/
def RegionActivePair.touchedAgentIds (p : RegionActivePair) (id : Nat) : Prop :=
  id = p.leftId ∨ id = p.rightId ∨ ∃ ag ∈ p.contractum, ag.agentId = id

/-- Insert a list of newly allocated contractum agents into the agent map. -/
def insertAgents : List RegionAgent → (Nat → Option RegionAgent) → (Nat → Option RegionAgent)
  | [], f => f
  | ag :: rest, f =>
      insertAgents rest (fun id => if id = ag.agentId then some ag else f id)

private theorem insertAgents_other (ags : List RegionAgent) (f : Nat → Option RegionAgent)
    (id : Nat) (hNot : ∀ ag ∈ ags, ag.agentId ≠ id) :
    insertAgents ags f id = f id := by
  induction ags generalizing f with
  | nil => rfl
  | cons ag rest ih =>
      simp only [insertAgents]
      rw [ih _ (fun a ha => hNot a (List.Mem.tail ag ha))]
      have hNe : id ≠ ag.agentId := Ne.symm (hNot ag (List.Mem.head rest))
      simp [hNe]

private theorem insertAgents_eq_of_mem (ags : List RegionAgent) (f g : Nat → Option RegionAgent)
    (id : Nat) (hIn : ∃ ag ∈ ags, ag.agentId = id) :
    insertAgents ags f id = insertAgents ags g id := by
  induction ags generalizing f g with
  | nil =>
      rcases hIn with ⟨_, hMem, _⟩
      cases hMem
  | cons ag rest ih =>
      simp only [insertAgents]
      by_cases hRest : ∃ a ∈ rest, a.agentId = id
      · exact ih _ _ hRest
      · have hNotRest : ∀ a ∈ rest, a.agentId ≠ id := fun a ha hEq => hRest ⟨a, ha, hEq⟩
        rw [insertAgents_other rest _ id hNotRest, insertAgents_other rest _ id hNotRest]
        rcases hIn with ⟨a, hMem, hId⟩
        cases hMem with
        | head => simp [hId]
        | tail _ hInR => exact absurd ⟨a, hInR, hId⟩ hRest

/-- State of a region-linear interaction net: linear byte memory, live agent map,
    fired redex indicator, and accumulated total work. -/
structure RegionNetState where
  mem       : Mem
  agents    : Nat → Option RegionAgent
  fired     : Nat → Bool
  totalWork : Nat

/-- Fire a single region-linear active pair: update memory strictly inside its write
    footprint, replace `(leftId, rightId)` with `contractum`, mark `pairId` fired,
    and account for `workCost`. -/
def fireActivePair (p : RegionActivePair) (st : RegionNetState) : RegionNetState where
  mem       := p.memStep st.mem
  agents    := insertAgents p.contractum
                 (fun id => if id = p.leftId ∨ id = p.rightId then none else st.agents id)
  fired     := fun id => if id = p.pairId then true else st.fired id
  totalWork := st.totalWork + p.workCost

/-- Two region-linear active pairs are independent/disjoint when they have distinct
    pair IDs, touch disjoint agent IDs, and satisfy Bernstein memory disjointness. -/
structure ActivePairsDisjoint (p1 p2 : RegionActivePair) : Prop where
  distinctPair  : p1.pairId ≠ p2.pairId
  disjointNodes : ∀ id, p1.touchedAgentIds id → ¬ p2.touchedAgentIds id
  noWW          : p1.writeFootprint.disjoint p2.writeFootprint
  noWR          : ∀ a, p1.writeFootprint.contains a → ¬ p2.readFootprint a
  noRW          : ∀ a, p2.writeFootprint.contains a → ¬ p1.readFootprint a

theorem ActivePairsDisjoint.symm {p1 p2 : RegionActivePair} (h : ActivePairsDisjoint p1 p2) :
    ActivePairsDisjoint p2 p1 where
  distinctPair  := h.distinctPair.symm
  disjointNodes := fun id h2 h1 => h.disjointNodes id h1 h2
  noWW          := fun a h2 h1 => h.noWW a h1 h2
  noWR          := h.noRW
  noRW          := h.noWR

private theorem active_pair_mem_commute {p1 p2 : RegionActivePair}
    (hDisj : ActivePairsDisjoint p1 p2) (m : Mem) :
    p2.memStep (p1.memStep m) = p1.memStep (p2.memStep m) := by
  funext a
  by_cases hW1 : p1.writeFootprint.contains a
  · have hNotW2 : ¬ p2.writeFootprint.contains a := hDisj.noWW a hW1
    rw [p2.writesOnly (p1.memStep m) a hNotW2]
    symm
    apply p1.readsOnly (p2.memStep m) m _ a hW1
    intro x hx
    have hNotW2x : ¬ p2.writeFootprint.contains x := fun hW2x => hDisj.noRW x hW2x hx
    exact p2.writesOnly m x hNotW2x
  · by_cases hW2 : p2.writeFootprint.contains a
    · rw [p1.writesOnly (p2.memStep m) a hW1]
      apply p2.readsOnly (p1.memStep m) m _ a hW2
      intro x hx
      have hNotW1x : ¬ p1.writeFootprint.contains x := fun hW1x => hDisj.noWR x hW1x hx
      exact p1.writesOnly m x hNotW1x
    · rw [p2.writesOnly (p1.memStep m) a hW2, p1.writesOnly m a hW1,
          p1.writesOnly (p2.memStep m) a hW1, p2.writesOnly m a hW2]

private theorem active_pair_agents_commute {p1 p2 : RegionActivePair}
    (hDisj : ActivePairsDisjoint p1 p2) (ags : Nat → Option RegionAgent) :
    insertAgents p2.contractum
      (fun id => if id = p2.leftId ∨ id = p2.rightId then none else
        insertAgents p1.contractum
          (fun id' => if id' = p1.leftId ∨ id' = p1.rightId then none else ags id') id) =
    insertAgents p1.contractum
      (fun id => if id = p1.leftId ∨ id = p1.rightId then none else
        insertAgents p2.contractum
          (fun id' => if id' = p2.leftId ∨ id' = p2.rightId then none else ags id') id) := by
  funext id
  by_cases hT1 : p1.touchedAgentIds id
  · have hNotT2 : ¬ p2.touchedAgentIds id := hDisj.disjointNodes id hT1
    have hNotC2 : ∀ ag ∈ p2.contractum, ag.agentId ≠ id :=
      fun ag hMem hEq => hNotT2 (Or.inr (Or.inr ⟨ag, hMem, hEq⟩))
    have hNotLR2 : ¬ (id = p2.leftId ∨ id = p2.rightId) := by
      intro hOr
      cases hOr with
      | inl hL => exact hNotT2 (Or.inl hL)
      | inr hR => exact hNotT2 (Or.inr (Or.inl hR))
    rw [insertAgents_other p2.contractum _ id hNotC2]
    simp only [hNotLR2, ite_false]
    by_cases hC1 : ∃ ag ∈ p1.contractum, ag.agentId = id
    · exact insertAgents_eq_of_mem p1.contractum _ _ id hC1
    · have hNotC1 : ∀ ag ∈ p1.contractum, ag.agentId ≠ id :=
        fun ag hMem hEq => hC1 ⟨ag, hMem, hEq⟩
      rw [insertAgents_other p1.contractum _ id hNotC1,
          insertAgents_other p1.contractum _ id hNotC1]
      have hLR1 : id = p1.leftId ∨ id = p1.rightId := by
        rcases hT1 with hL | hR | hC
        · exact Or.inl hL
        · exact Or.inr hR
        · exact absurd hC hC1
      simp [hLR1]
  · have hNotC1 : ∀ ag ∈ p1.contractum, ag.agentId ≠ id :=
      fun ag hMem hEq => hT1 (Or.inr (Or.inr ⟨ag, hMem, hEq⟩))
    have hNotLR1 : ¬ (id = p1.leftId ∨ id = p1.rightId) := by
      intro hOr
      cases hOr with
      | inl hL => exact hT1 (Or.inl hL)
      | inr hR => exact hT1 (Or.inr (Or.inl hR))
    rw [insertAgents_other p1.contractum _ id hNotC1]
    simp only [hNotLR1, ite_false]
    by_cases hC2 : ∃ ag ∈ p2.contractum, ag.agentId = id
    · exact insertAgents_eq_of_mem p2.contractum _ _ id hC2
    · have hNotC2 : ∀ ag ∈ p2.contractum, ag.agentId ≠ id :=
        fun ag hMem hEq => hC2 ⟨ag, hMem, hEq⟩
      rw [insertAgents_other p2.contractum _ id hNotC2,
          insertAgents_other p2.contractum _ id hNotC2]
      by_cases hLR2 : id = p2.leftId ∨ id = p2.rightId
      · simp [hLR2]
      · simp only [hLR2, ite_false]
        rw [insertAgents_other p1.contractum _ id hNotC1]
        simp [hNotLR1]

/-- **Region-Linear Interaction-Net Active-Pair Confluence (`inet_region_active_pair_confluent`):**
    Firing any two region-disjoint linear active pairs `p1, p2` commutes with exact
    diamond confluence across linear memory, live agent maps, fired indicators,
    and total work accounting. -/
theorem inet_region_active_pair_confluent {p1 p2 : RegionActivePair}
    (hDisj : ActivePairsDisjoint p1 p2) (st : RegionNetState) :
    fireActivePair p2 (fireActivePair p1 st) =
    fireActivePair p1 (fireActivePair p2 st) := by
  unfold fireActivePair
  have hMem := active_pair_mem_commute hDisj st.mem
  have hAgs := active_pair_agents_commute hDisj st.agents
  have hFired :
      (fun id => if id = p2.pairId then true else if id = p1.pairId then true else st.fired id) =
      (fun id => if id = p1.pairId then true else if id = p2.pairId then true else st.fired id) := by
    funext id
    by_cases h1 : id = p1.pairId <;> by_cases h2 : id = p2.pairId <;> simp [h1, h2]
  have hWork : (st.totalWork + p1.workCost) + p2.workCost =
               (st.totalWork + p2.workCost) + p1.workCost :=
    Nat.add_right_comm st.totalWork p1.workCost p2.workCost
  cases st
  simp only [RegionNetState.mk.injEq]
  exact ⟨hMem, hAgs, hFired, hWork⟩

/-- One-step reduction in a region-linear interaction net system (aligned with
    `OnixResearch/inets`'s `INet.Step` / `INet.StrongConfluent` abstraction):
    fires any unfired active pair in the independent redex system `sys`. -/
def RegionStep (sys : List RegionActivePair) (st st' : RegionNetState) : Prop :=
  ∃ p ∈ sys, st.fired p.pairId = false ∧ st' = fireActivePair p st

/-- Multi-step counted reduction (mirroring `INet.Steps` in `proofs/inets/InteractionNets.lean`). -/
inductive RegionSteps (sys : List RegionActivePair) : Nat → RegionNetState → RegionNetState → Prop where
  | refl (st : RegionNetState) : RegionSteps sys 0 st st
  | head {n : Nat} {a b c : RegionNetState} :
      RegionStep sys a b →
      RegionSteps sys n b c →
      RegionSteps sys (n + 1) a c

def RegionNormal (sys : List RegionActivePair) (st : RegionNetState) : Prop :=
  ∀ st', ¬ RegionStep sys st st'

private theorem regionSteps_trans {sys : List RegionActivePair} {n m : Nat} {a b c : RegionNetState}
    (h1 : RegionSteps sys n a b) (h2 : RegionSteps sys m b c) :
    RegionSteps sys (n + m) a c := by
  induction h1 with
  | refl => simpa using h2
  | head hs _ ih =>
      rw [Nat.add_right_comm]
      exact .head hs (ih h2)

private theorem pairwise_mem_rel {α : Type} {R : α → α → Prop}
    (hSym : ∀ x y, R x y → R y x) :
    ∀ {l : List α}, List.Pairwise R l → ∀ {x y : α}, x ∈ l → y ∈ l →
      (∀ z w, R z w → z ≠ w) → x ≠ y → R x y
  | [], _, _, _, hMem, _, _, _ => by cases hMem
  | hd :: tl, hP, x, y, hx, hy, hIrr, hNe => by
      cases hP with
      | cons hAll hTail =>
          cases hx with
          | head =>
              cases hy with
              | head => exact absurd rfl hNe
              | tail _ hy' => exact hAll y hy'
          | tail _ hx' =>
              cases hy with
              | head => exact hSym hd x (hAll x hx')
              | tail _ hy' => exact pairwise_mem_rel hSym hTail hx' hy' hIrr hNe

private theorem region_diamond {sys : List RegionActivePair}
    (hSys : List.Pairwise ActivePairsDisjoint sys)
    {a b c : RegionNetState}
    (hab : RegionStep sys a b) (hac : RegionStep sys a c) :
    b = c ∨ ∃ d, RegionStep sys b d ∧ RegionStep sys c d := by
  rcases hab with ⟨p1, hp1, hf1, rfl⟩
  rcases hac with ⟨p2, hp2, hf2, rfl⟩
  by_cases hEq : p1 = p2
  · subst hEq; exact Or.inl rfl
  · have hDisj : ActivePairsDisjoint p1 p2 :=
      pairwise_mem_rel (fun _ _ h => h.symm) hSys hp1 hp2
        (fun z w h hZW => h.distinctPair (by rw [hZW])) hEq
    refine Or.inr ⟨fireActivePair p2 (fireActivePair p1 a), ?_, ?_⟩
    · refine ⟨p2, hp2, ?_, rfl⟩
      simp [fireActivePair, hDisj.distinctPair.symm, hf2]
    · refine ⟨p1, hp1, ?_, inet_region_active_pair_confluent hDisj a⟩
      simp [fireActivePair, hDisj.distinctPair, hf1]

private theorem region_strip {sys : List RegionActivePair}
    (hSys : List.Pairwise ActivePairsDisjoint sys)
    {m : Nat} {a b c : RegionNetState}
    (hab : RegionStep sys a b) (hac : RegionSteps sys m a c) :
    ∃ d k l, RegionSteps sys k b d ∧ RegionSteps sys l c d ∧ 1 + k = m + l := by
  induction hac generalizing b with
  | refl a =>
      exact ⟨b, 0, 1, .refl b, .head hab (.refl b), rfl⟩
  | @head m a c1 c hac1 hrest ih =>
      rcases region_diamond hSys hab hac1 with rfl | ⟨e, hbe, hce⟩
      · exact ⟨c, m, 0, hrest, .refl c, by omega⟩
      · obtain ⟨d, k, l, hk, hl, heq⟩ := ih hce
        exact ⟨d, k + 1, l, .head hbe hk, hl, by omega⟩

/-- **Strong Confluence with Exact Step Counts (`inet_region_strong_confluent`):**
    Mirroring `INet.StrongConfluent.confluence` in `proofs/inets/InteractionNets.lean`,
    any two multi-step reductions of an independent region-linear active-pair system
    reconverge to a common state with equal total step counts (`n + k = m + l`),
    and normal forms are unique and reached in the exact same number of steps. -/
theorem inet_region_strong_confluent {sys : List RegionActivePair}
    (hSys : List.Pairwise ActivePairsDisjoint sys) :
    (∀ {n m : Nat} {a b c : RegionNetState},
      RegionSteps sys n a b → RegionSteps sys m a c →
      ∃ d k l, RegionSteps sys k b d ∧ RegionSteps sys l c d ∧ n + k = m + l) ∧
    (∀ {n m : Nat} {a b c : RegionNetState},
      RegionSteps sys n a b → RegionSteps sys m a c →
      RegionNormal sys b → RegionNormal sys c →
      b = c ∧ n = m) := by
  have hConf : ∀ {n m : Nat} {a b c : RegionNetState},
      RegionSteps sys n a b → RegionSteps sys m a c →
      ∃ d k l, RegionSteps sys k b d ∧ RegionSteps sys l c d ∧ n + k = m + l := by
    intro n m a b c h1 h2
    induction h1 generalizing m c with
    | refl a => exact ⟨c, m, 0, h2, .refl c, by omega⟩
    | @head n a a1 b hab hrest ih =>
        obtain ⟨d1, k1, l1, hk1, hl1, e1⟩ := region_strip hSys hab h2
        obtain ⟨d, k, l, hk, hl, e⟩ := ih hk1
        exact ⟨d, k, l1 + l, hk, regionSteps_trans hl1 hl, by omega⟩
  refine ⟨hConf, ?_⟩
  intro n m a b c h1 h2 hb hc
  obtain ⟨d, k, l, hk, hl, heq⟩ := hConf h1 h2
  cases hk with
  | refl =>
      cases hl with
      | refl => exact ⟨rfl, by omega⟩
      | head hs _ => exact absurd hs (hc _)
  | head hs _ => exact absurd hs (hb _)

/-- Sequential execution of a batch of active pairs (mirroring `INet.Net.fireSeq`). -/
def fireBatch : List RegionActivePair → RegionNetState → RegionNetState
  | [], st => st
  | p :: ps, st => fireBatch ps (fireActivePair p st)

/-- Total work cost of a batch of active pairs. -/
def batchWork : List RegionActivePair → Nat
  | [] => 0
  | p :: ps => p.workCost + batchWork ps

/-- Parallel critical-path span of firing a batch of disjoint active pairs simultaneously. -/
def batchParallelSpan : List RegionActivePair → Nat
  | [] => 0
  | p :: ps => Nat.max p.workCost (batchParallelSpan ps)

private theorem fireBatch_work :
    ∀ (ps : List RegionActivePair) (st : RegionNetState),
      (fireBatch ps st).totalWork = st.totalWork + batchWork ps
  | [], st => by simp [fireBatch, batchWork]
  | p :: ps, st => by
      simp only [fireBatch, batchWork]
      rw [fireBatch_work ps (fireActivePair p st)]
      simp only [fireActivePair]
      omega

private theorem batchParallelSpan_le_work :
    ∀ (ps : List RegionActivePair), batchParallelSpan ps ≤ batchWork ps
  | [] => Nat.le_refl 0
  | p :: ps => by
      simp only [batchParallelSpan, batchWork]
      have ih := batchParallelSpan_le_work ps
      exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans ih (Nat.le_add_left _ _)⟩

private theorem fireBatch_perm_aux :
    ∀ {ps1 ps2 : List RegionActivePair},
      List.Perm ps1 ps2 →
      List.Pairwise ActivePairsDisjoint ps1 →
      ∀ s : RegionNetState, fireBatch ps2 s = fireBatch ps1 s
  | _, _, .nil, _, _ => rfl
  | _, _, .cons x hPm', hP, s => by
      cases hP with
      | cons _ hTail => exact fireBatch_perm_aux hPm' hTail (fireActivePair x s)
  | _, _, .swap x y l, hP, s => by
      cases hP with
      | cons hY _ =>
          simp only [fireBatch]
          rw [inet_region_active_pair_confluent (hY x (List.Mem.head l)) s]
  | _, _, .trans h1 h2, hP, s => by
      have hMid := pairwise_of_perm (fun _ _ h => h.symm) h1 hP
      exact (fireBatch_perm_aux h2 hMid s).trans (fireBatch_perm_aux h1 hP s)

/-- **Region-Linear Interaction-Net Batch Confluence & Work/Span Theorem (`inet_batch_schedule_confluent`):**
    Any permutation `perm` of a pairwise disjoint batch of region-linear active pairs
    produces the exact same final `RegionNetState`, with exact total work
    `st.totalWork + batchWork pairs` and parallel span bounded by `batchWork pairs`. -/
theorem inet_batch_schedule_confluent {pairs perm : List RegionActivePair}
    (hDisj : List.Pairwise ActivePairsDisjoint pairs)
    (hPerm : List.Perm perm pairs) (st : RegionNetState) :
    fireBatch perm st = fireBatch pairs st ∧
    (fireBatch perm st).totalWork = st.totalWork + batchWork pairs ∧
    batchParallelSpan pairs ≤ batchWork pairs := by
  have hRes := fireBatch_perm_aux hPerm.symm hDisj st
  refine ⟨hRes, ?_, batchParallelSpan_le_work pairs⟩
  rw [hRes, fireBatch_work]

end NobleOmniActorsSem
