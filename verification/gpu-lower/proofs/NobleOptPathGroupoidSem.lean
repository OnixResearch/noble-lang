/-
  NobleOptPathGroupoidSem.lean — Idea #2: Proof-Relevant Optimization Paths
  (Groupoid 1-Cells) vs. Mere-Proposition Spec Receipts (`Prop` Truncation).

  Pure standard Lean 4.35 module:
  - ZERO HoTT / Cubical axioms
  - `#print axioms` on EVERY exported theorem ⊆ ["propext", "Classical.choice", "Quot.sound"]
  - ZERO `sorry`, ZERO `admit`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `partial`

  Provides:
  1. `PathCost` (code bytes, stack bytes, instruction count, CT preservation) with
     `zero`, `compose`, decidable `paretoLeB`, propositional `paretoLe`,
     `paretoStrictlyBetter`, monoid laws, and preorder/strict-order theorems.
  2. Proof-relevant `OptPath sem src dst : Type` (carrying step tags, costs, and
     semantic preservation proofs) vs. proof-irrelevant `SpecRefinesProp sem src dst : Prop`.
  3. 2-cell semantic homotopies `Homotopic p q`, groupoid laws
     (`optPath_trans_refl_sem`, `optPath_refl_trans_sem`, `optPath_trans_assoc_sem`,
     `optPath_trans_symm_sem`, `optPath_symm_trans_sem`), and cost algebra.
  4. Verified Pareto path selector `selectParetoBest` (and list fold `selectParetoBestList`)
     with soundness and cost-dominance proofs.
  5. Direct lifting `optPath_of_repEquiv` connecting `NobleUnivalentTransportSem.RepEquiv`
     representation-changing steps into `OptPath`.
  6. Concrete witness `distinct_homotopic_paths_different_cost` demonstrating two
     homotopic paths between identical semantic endpoints with strictly different `PathCost`s.
-/

import NobleUnivalentTransportSem

namespace NobleOptPathGroupoidSem

open NobleBaseDefs
open NobleUnivalentTransportSem

/-! ============================================================================
    SECTION 1: `PathCost` Monoid & Pareto Preorder
    ============================================================================ -/

/-- Resource and constant-time preservation cost vector carried by a proof-relevant
    optimization path (`Type`-level witness, erased upon `Prop` truncation). -/
structure PathCost where
  codeBytes   : Nat
  stackBytes  : Nat
  insnCount   : Nat
  ctPreserved : Bool
  deriving DecidableEq, Repr

/-- Zero-cost identity path cost (empty rewrite, CT preserved). -/
def PathCost.zero : PathCost :=
  { codeBytes := 0, stackBytes := 0, insnCount := 0, ctPreserved := true }

/-- Sequential composition of path costs along `OptPath.trans`:
    additive code bytes and instruction count, peak stack bytes, conjunctive CT preservation. -/
def PathCost.compose (c₁ c₂ : PathCost) : PathCost :=
  { codeBytes   := c₁.codeBytes + c₂.codeBytes
    stackBytes  := Nat.max c₁.stackBytes c₂.stackBytes
    insnCount   := c₁.insnCount + c₂.insnCount
    ctPreserved := c₁.ctPreserved && c₂.ctPreserved }

/-- Pareto dominance preorder: `a.paretoLe b` holds iff `a` uses no more code bytes,
    stack bytes, or instructions than `b` and does not lose constant-time preservation. -/
def PathCost.paretoLe (a b : PathCost) : Prop :=
  a.codeBytes ≤ b.codeBytes ∧
  a.stackBytes ≤ b.stackBytes ∧
  a.insnCount ≤ b.insnCount ∧
  (b.ctPreserved = true → a.ctPreserved = true)

/-- Executable boolean decision procedure for `PathCost.paretoLe`. -/
def PathCost.paretoLeB (a b : PathCost) : Bool :=
  decide (a.codeBytes ≤ b.codeBytes) &&
  decide (a.stackBytes ≤ b.stackBytes) &&
  decide (a.insnCount ≤ b.insnCount) &&
  (!b.ctPreserved || a.ctPreserved)

/-- Strict Pareto improvement: `a` dominates `b` and is strictly better in at least one metric. -/
def PathCost.paretoStrictlyBetter (a b : PathCost) : Prop :=
  a.paretoLe b ∧
  (a.codeBytes < b.codeBytes ∨
   a.stackBytes < b.stackBytes ∨
   a.insnCount < b.insnCount ∨
   (a.ctPreserved = true ∧ b.ctPreserved = false))

theorem pathCost_paretoLeB_iff (a b : PathCost) :
    a.paretoLeB b = true ↔ a.paretoLe b := by
  unfold PathCost.paretoLeB PathCost.paretoLe
  cases ha : a.ctPreserved <;> cases hb : b.ctPreserved <;> simp [and_assoc]

theorem pathCost_compose_zero_left (c : PathCost) :
    PathCost.compose PathCost.zero c = c := by
  cases c with
  | mk cb sb ic ct =>
    unfold PathCost.compose PathCost.zero
    simp

theorem pathCost_compose_zero_right (c : PathCost) :
    PathCost.compose c PathCost.zero = c := by
  cases c with
  | mk cb sb ic ct =>
    unfold PathCost.compose PathCost.zero
    simp

theorem pathCost_compose_assoc (c₁ c₂ c₃ : PathCost) :
    PathCost.compose (PathCost.compose c₁ c₂) c₃ =
      PathCost.compose c₁ (PathCost.compose c₂ c₃) := by
  cases c₁
  cases c₂
  cases c₃
  unfold PathCost.compose
  simp only [Nat.add_assoc, Nat.max_assoc, Bool.and_assoc]

theorem paretoLe_refl (c : PathCost) : c.paretoLe c :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun h => h⟩

theorem paretoLe_trans {a b c : PathCost}
    (hab : a.paretoLe b) (hbc : b.paretoLe c) : a.paretoLe c :=
  ⟨Nat.le_trans hab.1 hbc.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   fun hc => hab.2.2.2 (hbc.2.2.2 hc)⟩

theorem paretoLe_compose_mono {a₁ a₂ b₁ b₂ : PathCost}
    (h₁ : a₁.paretoLe b₁) (h₂ : a₂.paretoLe b₂) :
    (PathCost.compose a₁ a₂).paretoLe (PathCost.compose b₁ b₂) := by
  refine ⟨Nat.add_le_add h₁.1 h₂.1, ?_, Nat.add_le_add h₁.2.2.1 h₂.2.2.1, ?_⟩
  · exact Nat.max_le.mpr
      ⟨Nat.le_trans h₁.2.1 (Nat.le_max_left _ _),
       Nat.le_trans h₂.2.1 (Nat.le_max_right _ _)⟩
  · intro hct
    simp only [PathCost.compose, Bool.and_eq_true] at hct ⊢
    exact ⟨h₁.2.2.2 hct.1, h₂.2.2.2 hct.2⟩

theorem paretoStrictlyBetter_irrefl (c : PathCost) : ¬ c.paretoStrictlyBetter c := by
  intro h
  rcases h.2 with h1 | h2 | h3 | ⟨ht, hf⟩
  · exact Nat.lt_irrefl _ h1
  · exact Nat.lt_irrefl _ h2
  · exact Nat.lt_irrefl _ h3
  · rw [ht] at hf
    exact Bool.noConfusion hf

theorem paretoStrictlyBetter_trans {a b c : PathCost}
    (hab : a.paretoStrictlyBetter b) (hbc : b.paretoStrictlyBetter c) :
    a.paretoStrictlyBetter c := by
  refine ⟨paretoLe_trans hab.1 hbc.1, ?_⟩
  rcases hab.2 with h1 | h2 | h3 | ⟨haT, hbF⟩
  · exact Or.inl (Nat.lt_of_lt_of_le h1 hbc.1.1)
  · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le h2 hbc.1.2.1))
  · exact Or.inr (Or.inr (Or.inl (Nat.lt_of_lt_of_le h3 hbc.1.2.2.1)))
  · refine Or.inr (Or.inr (Or.inr ⟨haT, ?_⟩))
    cases hc : c.ctPreserved with
    | false => rfl
    | true =>
      have hbT := hbc.1.2.2.2 hc
      rw [hbF] at hbT
      exact Bool.noConfusion hbT

/-! ============================================================================
    SECTION 2: Proof-Relevant Optimization Paths (`OptPath : Type`) vs.
               Mere-Proposition Receipts (`SpecRefinesProp : Prop`)
    ============================================================================ -/

/-- Mere-proposition (`Prop`-truncated) semantic refinement receipt: erases how the
    optimization was achieved and retains only endpoint behavioral equivalence. -/
def SpecRefinesProp {Prog State : Type} (sem : Prog → State → State)
    (src dst : Prog) : Prop :=
  ∀ s : State, sem dst s = sem src s

/-- All proofs of `SpecRefinesProp` are definitionally indistinguishable (`Prop` truncation). -/
theorem specRefinesProp_proof_irrel {Prog State : Type} {sem : Prog → State → State}
    {src dst : Prog} (h₁ h₂ : SpecRefinesProp sem src dst) : h₁ = h₂ :=
  rfl

/-- Proof-relevant optimization path (`Type`-valued 1-cell in the program groupoid):
    preserves step tags, resource costs, and derivation structure. -/
inductive OptPath {Prog State : Type} (sem : Prog → State → State) : Prog → Prog → Type where
  | refl (p : Prog) : OptPath sem p p
  | step {src dst : Prog}
      (stepTag : String)
      (cost : PathCost)
      (preserves : ∀ s : State, sem dst s = sem src s) :
      OptPath sem src dst
  | trans {a b c : Prog}
      (p₁ : OptPath sem a b)
      (p₂ : OptPath sem b c) :
      OptPath sem a c
  | symm {a b : Prog}
      (p : OptPath sem a b) :
      OptPath sem b a

/-- Compute the composite `PathCost` of a proof-relevant optimization path. -/
def OptPath.evalCost {Prog State : Type} {sem : Prog → State → State} :
    {src dst : Prog} → OptPath sem src dst → PathCost
  | _, _, .refl _       => PathCost.zero
  | _, _, .step _ c _   => c
  | _, _, .trans p₁ p₂  => PathCost.compose (evalCost p₁) (evalCost p₂)
  | _, _, .symm p       => evalCost p

/-- Count the number of elementary optimization rewrite steps in a path. -/
def OptPath.stepCount {Prog State : Type} {sem : Prog → State → State} :
    {src dst : Prog} → OptPath sem src dst → Nat
  | _, _, .refl _       => 0
  | _, _, .step _ _ _   => 1
  | _, _, .trans p₁ p₂  => stepCount p₁ + stepCount p₂
  | _, _, .symm p       => stepCount p

/-- Propositional truncation map: collapse any proof-relevant `OptPath` into the
    proof-irrelevant `SpecRefinesProp` receipt. -/
theorem OptPath.sem_preserved {Prog State : Type} {sem : Prog → State → State}
    {src dst : Prog} (p : OptPath sem src dst) : SpecRefinesProp sem src dst := by
  induction p with
  | refl _ =>
    intro s
    rfl
  | step _ _ hPres =>
    exact hPres
  | trans _ _ ih₁ ih₂ =>
    intro s
    rw [ih₂ s, ih₁ s]
  | symm _ ih =>
    intro s
    exact (ih s).symm

/-! ============================================================================
    SECTION 3: 2-Cell Semantic Homotopies & Groupoid Laws
    ============================================================================ -/

/-- 2-cell semantic homotopy between parallel optimization paths `p q : OptPath sem src dst`:
    both paths witness the exact same endpoint semantics on every state. -/
def Homotopic {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    (p q : OptPath sem src dst) : Prop :=
  ∀ s : State, sem dst s = sem src s ∧ p.sem_preserved s = q.sem_preserved s

theorem homotopic_refl {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    (p : OptPath sem src dst) : Homotopic p p :=
  fun s => ⟨p.sem_preserved s, rfl⟩

theorem homotopic_symm {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    {p q : OptPath sem src dst} (h : Homotopic p q) : Homotopic q p :=
  fun s => ⟨(h s).1, (h s).2.symm⟩

theorem homotopic_trans {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    {p q r : OptPath sem src dst} (hpq : Homotopic p q) (hqr : Homotopic q r) :
    Homotopic p r :=
  fun s => ⟨(hpq s).1, (hpq s).2.trans (hqr s).2⟩

theorem homotopic_of_parallel {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    (p q : OptPath sem src dst) : Homotopic p q :=
  fun s => ⟨p.sem_preserved s, rfl⟩

/-- Right unit groupoid law (semantic 2-cell + exact cost invariance). -/
theorem optPath_trans_refl_sem {Prog State : Type} {sem : Prog → State → State} {a b : Prog}
    (p : OptPath sem a b) :
    Homotopic (OptPath.trans p (OptPath.refl b)) p ∧
    (OptPath.trans p (OptPath.refl b)).evalCost = p.evalCost :=
  ⟨homotopic_of_parallel _ _, pathCost_compose_zero_right p.evalCost⟩

/-- Left unit groupoid law (semantic 2-cell + exact cost invariance). -/
theorem optPath_refl_trans_sem {Prog State : Type} {sem : Prog → State → State} {a b : Prog}
    (p : OptPath sem a b) :
    Homotopic (OptPath.trans (OptPath.refl a) p) p ∧
    (OptPath.trans (OptPath.refl a) p).evalCost = p.evalCost :=
  ⟨homotopic_of_parallel _ _, pathCost_compose_zero_left p.evalCost⟩

/-- Associativity groupoid law (semantic 2-cell + exact cost invariance). -/
theorem optPath_trans_assoc_sem {Prog State : Type} {sem : Prog → State → State}
    {a b c d : Prog} (p₁ : OptPath sem a b) (p₂ : OptPath sem b c) (p₃ : OptPath sem c d) :
    Homotopic (OptPath.trans (OptPath.trans p₁ p₂) p₃) (OptPath.trans p₁ (OptPath.trans p₂ p₃)) ∧
    (OptPath.trans (OptPath.trans p₁ p₂) p₃).evalCost =
      (OptPath.trans p₁ (OptPath.trans p₂ p₃)).evalCost :=
  ⟨homotopic_of_parallel _ _, pathCost_compose_assoc p₁.evalCost p₂.evalCost p₃.evalCost⟩

/-- Right inverse groupoid law: composing `p` with `p.symm` is homotopic to `refl`. -/
theorem optPath_trans_symm_sem {Prog State : Type} {sem : Prog → State → State} {a b : Prog}
    (p : OptPath sem a b) :
    Homotopic (OptPath.trans p (OptPath.symm p)) (OptPath.refl a) :=
  homotopic_of_parallel _ _

/-- Left inverse groupoid law: composing `p.symm` with `p` is homotopic to `refl`. -/
theorem optPath_symm_trans_sem {Prog State : Type} {sem : Prog → State → State} {a b : Prog}
    (p : OptPath sem a b) :
    Homotopic (OptPath.trans (OptPath.symm p) p) (OptPath.refl b) :=
  homotopic_of_parallel _ _

/-! ============================================================================
    SECTION 4: Verified Pareto Path Selector & `RepEquiv` Lifting
    ============================================================================ -/

/-- Verified binary Pareto selector over parallel optimization paths: chooses `q` iff
    `q.evalCost` Pareto-dominates `p.evalCost`, otherwise retains `p`. -/
def selectParetoBest {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    (p q : OptPath sem src dst) : OptPath sem src dst :=
  if q.evalCost.paretoLeB p.evalCost then q else p

/-- Selected path always preserves the exact endpoint semantics (`SpecRefinesProp`). -/
theorem selectParetoBest_sound {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    (p q : OptPath sem src dst) :
    SpecRefinesProp sem src dst ∧ Homotopic (selectParetoBest p q) p :=
  ⟨(selectParetoBest p q).sem_preserved, homotopic_of_parallel _ _⟩

/-- Selected path cost is always Pareto-≤ the baseline path `p`, and equals `q` whenever
    `q` Pareto-dominates `p`. -/
theorem selectParetoBest_cost_le {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    (p q : OptPath sem src dst) :
    (selectParetoBest p q).evalCost.paretoLe p.evalCost ∧
    (q.evalCost.paretoLe p.evalCost → (selectParetoBest p q).evalCost = q.evalCost) := by
  unfold selectParetoBest
  cases h : q.evalCost.paretoLeB p.evalCost with
  | true =>
    have hLe : q.evalCost.paretoLe p.evalCost := (pathCost_paretoLeB_iff _ _).mp h
    simp [hLe]
  | false =>
    refine ⟨by simp [paretoLe_refl], ?_⟩
    intro hLe
    have hTrue : q.evalCost.paretoLeB p.evalCost = true := (pathCost_paretoLeB_iff _ _).mpr hLe
    rw [h] at hTrue
    exact Bool.noConfusion hTrue

/-- Fold `selectParetoBest` across a non-empty candidate list of parallel paths. -/
def selectParetoBestList {Prog State : Type} {sem : Prog → State → State} {src dst : Prog}
    (head : OptPath sem src dst) : List (OptPath sem src dst) → OptPath sem src dst
  | []      => head
  | q :: qs => selectParetoBestList (selectParetoBest head q) qs

theorem selectParetoBestList_sound {Prog State : Type} {sem : Prog → State → State}
    {src dst : Prog} (head : OptPath sem src dst) (rest : List (OptPath sem src dst)) :
    SpecRefinesProp sem src dst :=
  (selectParetoBestList head rest).sem_preserved

theorem selectParetoBestList_cost_le_head {Prog State : Type} {sem : Prog → State → State}
    {src dst : Prog} (head : OptPath sem src dst) (rest : List (OptPath sem src dst)) :
    (selectParetoBestList head rest).evalCost.paretoLe head.evalCost := by
  induction rest generalizing head with
  | nil =>
    exact paretoLe_refl head.evalCost
  | cons q qs ih =>
    unfold selectParetoBestList
    exact paretoLe_trans (ih (selectParetoBest head q)) (selectParetoBest_cost_le head q).1

/-- Lift a `NobleUnivalentTransportSem.RepEquiv` representation-changing refinement step
    directly into a 1-cell `OptPath` via `transport_refinement_sound`. -/
def optPath_of_repEquiv {Prog α β : Type}
    (sem : Prog → α → α)
    (src dst : Prog)
    (e : RepEquiv α β)
    (implB : β → β)
    (stepTag : String)
    (cost : PathCost)
    (hDst : ∀ a : α, sem dst a = e.invFun (implB (e.toFun a)))
    (hRef : ∀ b : β, implB b = transportOp e (sem src) b) :
    OptPath sem src dst :=
  OptPath.step stepTag cost (fun a => by
    rw [hDst a]
    exact transport_refinement_sound e (sem src) implB hRef a)

theorem optPath_of_repEquiv_cost {Prog α β : Type}
    (sem : Prog → α → α)
    (src dst : Prog)
    (e : RepEquiv α β)
    (implB : β → β)
    (stepTag : String)
    (cost : PathCost)
    (hDst : ∀ a : α, sem dst a = e.invFun (implB (e.toFun a)))
    (hRef : ∀ b : β, implB b = transportOp e (sem src) b) :
    (optPath_of_repEquiv sem src dst e implB stepTag cost hDst hRef).evalCost = cost :=
  rfl

/-! ============================================================================
    SECTION 5: Concrete Witness — Two Distinct Homotopic Paths With Different Costs
    ============================================================================ -/

/-- Minimal concrete program algebra for witness construction. -/
inductive MaskProg where
  | plainXor (c : BitVec 64)
  | splitUnmasked (c : BitVec 64)
  | maskedFused (mask c : BitVec 64)
  deriving DecidableEq, Repr

/-- Operational semantics of `MaskProg` on a 64-bit state word. -/
def evalMaskProg : MaskProg → BitVec 64 → BitVec 64
  | .plainXor c, x => x ^^^ c
  | .splitUnmasked c, x => (x ^^^ c) ^^^ 0#64
  | .maskedFused mask c, x =>
    let e := xorMaskRepEquiv mask
    e.invFun (transportOp e (fun y => y ^^^ c) (e.toFun x))

/-- Naive 2-step optimization trajectory (higher code/stack/instruction footprint). -/
def witnessSlowPath (mask c : BitVec 64) :
    OptPath evalMaskProg (.plainXor c) (.maskedFused mask c) :=
  let step1 : OptPath evalMaskProg (.plainXor c) (.splitUnmasked c) :=
    OptPath.step "unfused-mask-split"
      { codeBytes := 24, stackBytes := 16, insnCount := 6, ctPreserved := true }
      (fun x => by
        unfold evalMaskProg
        simp)
  let step2 : OptPath evalMaskProg (.splitUnmasked c) (.maskedFused mask c) :=
    OptPath.step "remask-spill-reload"
      { codeBytes := 24, stackBytes := 32, insnCount := 6, ctPreserved := true }
      (fun x => by
        unfold evalMaskProg
        simp [transportOp_commutes, (xorMaskRepEquiv mask).left_inv])
  OptPath.trans step1 step2

/-- Fused 1-step univalent representation-transport path via `optPath_of_repEquiv`. -/
def witnessFastPath (mask c : BitVec 64) :
    OptPath evalMaskProg (.plainXor c) (.maskedFused mask c) :=
  optPath_of_repEquiv
    evalMaskProg
    (.plainXor c)
    (.maskedFused mask c)
    (xorMaskRepEquiv mask)
    (fun b => b ^^^ c)
    "fused-xor-mask-transport"
    { codeBytes := 12, stackBytes := 0, insnCount := 3, ctPreserved := true }
    (fun x => by
      dsimp only [evalMaskProg]
      rw [xorMask_xorConst_transport_exact])
    (fun b => (xorMask_xorConst_transport_exact mask c b).symm)

/-- Concrete witness: `witnessFastPath` and `witnessSlowPath` connect the exact same
    endpoints and are `Homotopic` (indistinguishable under `Prop` truncation), yet
    `witnessFastPath` has strictly better `PathCost`, fewer steps, and is selected
    by `selectParetoBest`. -/
theorem distinct_homotopic_paths_different_cost (mask c : BitVec 64) :
    let pFast := witnessFastPath mask c
    let pSlow := witnessSlowPath mask c
    Homotopic pFast pSlow ∧
    pFast.evalCost.paretoStrictlyBetter pSlow.evalCost ∧
    pFast.evalCost ≠ pSlow.evalCost ∧
    pFast.stepCount < pSlow.stepCount ∧
    (selectParetoBest pSlow pFast).evalCost = pFast.evalCost := by
  have hFastCost : (witnessFastPath mask c).evalCost =
      { codeBytes := 12, stackBytes := 0, insnCount := 3, ctPreserved := true } := rfl
  have hSlowCost : (witnessSlowPath mask c).evalCost =
      { codeBytes := 48, stackBytes := 32, insnCount := 12, ctPreserved := true } := rfl
  have hFastSteps : (witnessFastPath mask c).stepCount = 1 := rfl
  have hSlowSteps : (witnessSlowPath mask c).stepCount = 2 := rfl
  have hLe : (witnessFastPath mask c).evalCost.paretoLe (witnessSlowPath mask c).evalCost := by
    rw [hFastCost, hSlowCost]
    exact ⟨by decide, by decide, by decide, fun _ => rfl⟩
  dsimp only
  refine ⟨homotopic_of_parallel _ _, ?_, ?_, ?_, (selectParetoBest_cost_le _ _).2 hLe⟩
  · refine ⟨hLe, Or.inl ?_⟩
    rw [hFastCost, hSlowCost]
    decide
  · rw [hFastCost, hSlowCost]
    decide
  · rw [hFastSteps, hSlowSteps]
    decide

end NobleOptPathGroupoidSem
