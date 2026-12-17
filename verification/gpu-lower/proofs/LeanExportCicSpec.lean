/-!
# LeanExportCicSpec — Pure Lean 4.35 Formal CIC Export Kernel Specification

Formalizes the Calculus of Inductive Constructions (CIC) export kernel specification
for Noble's `#![no_std]` `NoStdLeanKernel` and `NLD1` Merkle-delta overlay (`r[NKERN-SOUND-01]`).

Contents:
1. Universe level algebra (`CicLevel`, `evalLevel`, `normLevel`, `levelLeq`, `levelEq`,
   `isStrictPropLevel`) with semantic soundness proofs and constructive refutation of
   `Sort u` parametric `Prop` spoofing.
2. De Bruijn expression syntax (`CicExpr`), lifting, substitution, universe instantiation,
   closedness, and environment declarations (`CicDecl`, `CicEnv`).
3. Mutual-SCC strict positivity (`ctorStrictlyPositive`, `indBlockMutualSccValid`),
   pinned `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS` (8 `Lean.Syntax` declarations),
   permitted axiom closure `⊆ ["propext", "Classical.choice", "Quot.sound"]`,
   single-constructor `Eq` quotient validation, and constructive negative refutations.
4. Definitional equality (`CicDefEq`: β, ζ, δ, ι, K-like, function/structure η,
   `Proj`, `Quot.lift`/`Quot.ind`, `Nat` literals, and strictly `Sort 0`-guarded
   `Prop` proof irrelevance) and bidirectional typing (`CicHasType`).
5. `NLD1` `CicBaseEnvCheckpoint` delta overlay soundness (`delta_overlay_preserves_wf`,
   non-shadowing lookup preservation, and constructive refutation of delta shadowing).
6. Fuel-bounded executable checker (`checkExprFuel`, `checkEnvFuel`, `checkTheoremFuel`)
   with fail-closed zero-fuel termination (`fuel_zero_fails_closed`) and end-to-end
   soundness (`fuel_bounded_checker_sound`).

Zero local imports, zero `sorryAx`, zero native axioms (`#print axioms ⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace Noble.LeanExportCicSpec

-- ============================================================================
-- 1. Universe Level Algebra & Soundness
-- ============================================================================

/-- Lean 4.35 universe level AST. -/
inductive CicLevel : Type where
  | zero : CicLevel
  | succ : CicLevel → CicLevel
  | max : CicLevel → CicLevel → CicLevel
  | imax : CicLevel → CicLevel → CicLevel
  | param : Nat → CicLevel
  deriving DecidableEq, Repr

/-- Exact Lean 4 `imax` arithmetic semantics on `Nat`. -/
def evalIMax (a b : Nat) : Nat :=
  if b = 0 then 0 else Nat.max a b

/-- Denotational semantics of universe levels under an arbitrary parameter valuation `ρ`. -/
def evalLevel (ρ : Nat → Nat) : CicLevel → Nat
  | .zero => 0
  | .succ a => evalLevel ρ a + 1
  | .max a b => Nat.max (evalLevel ρ a) (evalLevel ρ b)
  | .imax a b => evalIMax (evalLevel ρ a) (evalLevel ρ b)
  | .param p => ρ p

theorem imax_zero_right (ρ : Nat → Nat) (a : CicLevel) :
    evalLevel ρ (.imax a .zero) = 0 := by
  simp [evalLevel, evalIMax]

theorem imax_succ_right (ρ : Nat → Nat) (a b : CicLevel) :
    evalLevel ρ (.imax a (.succ b)) = Nat.max (evalLevel ρ a) (evalLevel ρ (.succ b)) := by
  simp [evalLevel, evalIMax]

theorem imax_zero_left (ρ : Nat → Nat) (b : CicLevel) :
    evalLevel ρ (.imax .zero b) = evalLevel ρ b := by
  simp only [evalLevel, evalIMax]
  split
  · next h => exact h.symm
  · exact Nat.zero_max _

theorem imax_self (ρ : Nat → Nat) (a : CicLevel) :
    evalLevel ρ (.imax a a) = evalLevel ρ a := by
  simp only [evalLevel, evalIMax]
  split
  · next h => exact h.symm
  · exact Nat.max_self _

/-- Sound syntactic check that a universe level evaluates to `> 0` under EVERY valuation. -/
def isDefinitelyNonZero : CicLevel → Bool
  | .zero => false
  | .param _ => false
  | .succ _ => true
  | .max a b => isDefinitelyNonZero a || isDefinitelyNonZero b
  | .imax _ b => isDefinitelyNonZero b

theorem isDefinitelyNonZero_sound (l : CicLevel) (h : isDefinitelyNonZero l = true) :
    ∀ ρ, 0 < evalLevel ρ l := by
  induction l with
  | zero => simp [isDefinitelyNonZero] at h
  | param _ => simp [isDefinitelyNonZero] at h
  | succ a _ =>
      intro ρ
      simp [evalLevel]
  | max a b iha ihb =>
      intro ρ
      simp only [isDefinitelyNonZero, Bool.or_eq_true] at h
      simp only [evalLevel]
      cases h with
      | inl ha => exact Nat.lt_of_lt_of_le (iha ha ρ) (Nat.le_max_left _ _)
      | inr hb => exact Nat.lt_of_lt_of_le (ihb hb ρ) (Nat.le_max_right _ _)
  | imax a b _ ihb =>
      intro ρ
      simp only [isDefinitelyNonZero] at h
      have hb := ihb h ρ
      have hne : evalLevel ρ b ≠ 0 := Nat.ne_of_gt hb
      simp only [evalLevel, evalIMax, hne, ↓reduceIte]
      exact Nat.lt_of_lt_of_le hb (Nat.le_max_right _ _)

/-- Strip leading `Succ` constructors into `(base, offset)`. -/
def toOffset : CicLevel → CicLevel × Nat
  | .succ inner =>
      let (b, k) := toOffset inner
      (b, k + 1)
  | other => (other, 0)

theorem toOffset_sound (l : CicLevel) (ρ : Nat → Nat) :
    evalLevel ρ (toOffset l).1 + (toOffset l).2 = evalLevel ρ l := by
  induction l with
  | zero => simp [toOffset, evalLevel]
  | param _ => simp [toOffset, evalLevel]
  | max _ _ _ _ => simp [toOffset, evalLevel]
  | imax _ _ _ _ => simp [toOffset, evalLevel]
  | succ inner ih =>
      simp only [toOffset, evalLevel]
      omega

/-- Re-apply `n` nested `Succ` constructors. -/
def addOffset (base : CicLevel) : Nat → CicLevel
  | 0 => base
  | n + 1 => .succ (addOffset base n)

theorem addOffset_eval (ρ : Nat → Nat) (base : CicLevel) (n : Nat) :
    evalLevel ρ (addOffset base n) = evalLevel ρ base + n := by
  induction n with
  | zero => simp [addOffset]
  | succ k ih =>
      simp only [addOffset, evalLevel, ih]
      omega

/-- Smart `max` constructor matching `NoStdLeanKernel::mk_max`. -/
def mkMax (a b : CicLevel) : CicLevel :=
  if a == b then a
  else if a == .zero then b
  else if b == .zero then a
  else
    let (ba, oa) := toOffset a
    let (bb, ob) := toOffset b
    if ba == bb then
      if oa >= ob then a else b
    else
      .max a b

theorem mkMax_sound (ρ : Nat → Nat) (a b : CicLevel) :
    evalLevel ρ (mkMax a b) = Nat.max (evalLevel ρ a) (evalLevel ρ b) := by
  unfold mkMax
  split
  · next hab =>
      have hEq : a = b := eq_of_beq hab
      subst hEq
      simp
  · split
    · next ha0 =>
        have hEq : a = .zero := eq_of_beq ha0
        subst hEq
        simp [evalLevel]
    · split
      · next hb0 =>
          have hEq : b = .zero := eq_of_beq hb0
          subst hEq
          simp [evalLevel]
      · dsimp only
        have haOff := toOffset_sound a ρ
        have hbOff := toOffset_sound b ρ
        split
        · next hbb =>
            have hBaseEq : (toOffset a).1 = (toOffset b).1 := eq_of_beq hbb
            rw [hBaseEq] at haOff
            split <;> simp only [Nat.max_def] <;> split <;> omega
        · simp [evalLevel]

/-- Smart `imax` constructor matching `NoStdLeanKernel::mk_imax`. -/
def mkIMax (a b : CicLevel) : CicLevel :=
  if b == .zero then .zero
  else if isDefinitelyNonZero b then mkMax a b
  else if a == .zero || a == b then b
  else .imax a b

theorem mkIMax_sound (ρ : Nat → Nat) (a b : CicLevel) :
    evalLevel ρ (mkIMax a b) = evalIMax (evalLevel ρ a) (evalLevel ρ b) := by
  unfold mkIMax
  split
  · next hb0 =>
      have hEq : b = .zero := eq_of_beq hb0
      subst hEq
      simp [evalLevel, evalIMax]
  · split
    · next hnz =>
        have hpos : 0 < evalLevel ρ b := isDefinitelyNonZero_sound b hnz ρ
        have hne : evalLevel ρ b ≠ 0 := Nat.ne_of_gt hpos
        rw [mkMax_sound]
        simp [evalIMax, hne]
    · split
      · next ha =>
          simp only [Bool.or_eq_true, beq_iff_eq] at ha
          cases ha with
          | inl h0 =>
              subst h0
              exact (imax_zero_left ρ b).symm
          | inr hEq =>
              subst hEq
              exact (imax_self ρ a).symm
      · simp [evalLevel]

/-- Structural level normalizer preserving denotational semantics under all valuations. -/
def normLevel : CicLevel → CicLevel
  | .zero => .zero
  | .param p => .param p
  | .succ a => .succ (normLevel a)
  | .max a b => mkMax (normLevel a) (normLevel b)
  | .imax a b => mkIMax (normLevel a) (normLevel b)

theorem normLevel_sound (ρ : Nat → Nat) (l : CicLevel) :
    evalLevel ρ (normLevel l) = evalLevel ρ l := by
  induction l with
  | zero => rfl
  | param _ => rfl
  | succ a ih => simp [normLevel, evalLevel, ih]
  | max a b iha ihb => simp [normLevel, mkMax_sound, evalLevel, iha, ihb]
  | imax a b iha ihb => simp [normLevel, mkIMax_sound, evalLevel, iha, ihb]

/-- Substitute a single universe parameter `p` with `rep` (preserving smart normalization). -/
def substLevelParam (p : Nat) (rep : CicLevel) : CicLevel → CicLevel
  | .zero => .zero
  | .param q => if q == p then rep else .param q
  | .succ a => .succ (substLevelParam p rep a)
  | .max a b => mkMax (substLevelParam p rep a) (substLevelParam p rep b)
  | .imax a b => mkIMax (substLevelParam p rep a) (substLevelParam p rep b)

theorem substLevelParam_eval (ρ : Nat → Nat) (p : Nat) (rep l : CicLevel) :
    evalLevel ρ (substLevelParam p rep l) =
      evalLevel (fun q => if q == p then evalLevel ρ rep else ρ q) l := by
  induction l with
  | zero => rfl
  | param q =>
      simp only [substLevelParam, evalLevel]
      by_cases hqp : q == p
      · simp [hqp]
      · simp [hqp, evalLevel]
  | succ a ih => simp [substLevelParam, evalLevel, ih]
  | max a b iha ihb => simp [substLevelParam, mkMax_sound, evalLevel, iha, ihb]
  | imax a b iha ihb => simp [substLevelParam, mkIMax_sound, evalLevel, iha, ihb]

/-- Locate a universe parameter in the right-hand argument of an `IMax` for case-splitting. -/
def findIMaxParam : CicLevel → Option Nat
  | .zero => none
  | .param _ => none
  | .succ a => findIMaxParam a
  | .max a b =>
      match findIMaxParam a with
      | some p => some p
      | none => findIMaxParam b
  | .imax a b =>
      match b with
      | .param p => some p
      | _ =>
          match findIMaxParam b with
          | some p => some p
          | none => findIMaxParam a

/-- Fuel-bounded `a <= b + balance` checker without `IMax` param splitting. -/
def levelLeqNoIMax : Nat → CicLevel → CicLevel → Int → Bool
  | 0, _, _, _ => false
  | fuel + 1, a, b, bal =>
      let (ba, oa) := toOffset a
      let (bb, ob) := toOffset b
      let net : Int := bal + (ob : Int) - (oa : Int)
      if ba == .zero && decide (net ≥ 0) then
        true
      else
        match ba, bb with
        | .max a1 a2, _ =>
            levelLeqNoIMax fuel a1 bb net && levelLeqNoIMax fuel a2 bb net
        | _, .max b1 b2 =>
            levelLeqNoIMax fuel ba b1 net || levelLeqNoIMax fuel ba b2 net
        | .zero, _ => decide (net ≥ 0)
        | .param p1, .param p2 => (p1 == p2) && decide (net ≥ 0)
        | .imax a1 a2, _ =>
            levelLeqNoIMax fuel a1 bb net && levelLeqNoIMax fuel a2 bb net
        | _, .imax b1 b2 =>
            levelLeqNoIMax fuel ba b2 net ||
              (isDefinitelyNonZero b2 && levelLeqNoIMax fuel ba b1 net)
        | .param _, .zero => false
        | .succ _, _ => false
        | _, .succ _ => false

private theorem evalIMax_le_max (x y : Nat) : evalIMax x y ≤ Nat.max x y := by
  unfold evalIMax
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

private theorem evalIMax_ge_right_when_pos (x y : Nat) (hy : 0 < y) :
    evalIMax x y = Nat.max x y := by
  have hne : y ≠ 0 := Nat.ne_of_gt hy
  simp [evalIMax, hne]

private theorem evalIMax_ge_right (x y : Nat) : y ≤ evalIMax x y := by
  unfold evalIMax
  split
  · next h => omega
  · exact Nat.le_max_right x y

theorem levelLeqNoIMax_sound :
    ∀ (fuel : Nat) (a b : CicLevel) (bal : Int),
      levelLeqNoIMax fuel a b bal = true →
      ∀ ρ, (evalLevel ρ a : Int) ≤ (evalLevel ρ b : Int) + bal
  | 0, _, _, _, h, _ => by simp [levelLeqNoIMax] at h
  | fuel + 1, a, b, bal, h, ρ => by
      have haOff := toOffset_sound a ρ
      have hbOff := toOffset_sound b ρ
      unfold levelLeqNoIMax at h
      dsimp only at h
      generalize hbaEq : (toOffset a).1 = ba at h haOff
      generalize hoaEq : (toOffset a).2 = oa at h haOff
      generalize hbbEq : (toOffset b).1 = bb at h hbOff
      generalize hobEq : (toOffset b).2 = ob at h hbOff
      suffices hGoal : (evalLevel ρ ba : Int) ≤ (evalLevel ρ bb : Int) + (bal + (ob : Int) - (oa : Int)) by
        omega
      generalize hNet : bal + (ob : Int) - (oa : Int) = net at h ⊢
      by_cases hZeroFast : (ba == .zero && decide (net ≥ 0)) = true
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hZeroFast
        rcases hZeroFast with ⟨hba, hnet⟩
        rw [hba]
        simp only [evalLevel]
        omega
      · simp only [hZeroFast, Bool.false_eq_true, ↓reduceIte] at h
        cases ba with
        | max a1 a2 =>
            simp only [Bool.and_eq_true] at h
            have h1 := levelLeqNoIMax_sound fuel a1 bb net h.1 ρ
            have h2 := levelLeqNoIMax_sound fuel a2 bb net h.2 ρ
            simp only [evalLevel, Nat.max_def]
            split <;> omega
        | imax a1 a2 =>
            cases bb with
            | max b1 b2 =>
                simp only [Bool.or_eq_true] at h
                cases h with
                | inl h1 =>
                    have ih := levelLeqNoIMax_sound fuel (.imax a1 a2) b1 net h1 ρ
                    simp only [evalLevel, Nat.max_def] at ih ⊢
                    split <;> omega
                | inr h2 =>
                    have ih := levelLeqNoIMax_sound fuel (.imax a1 a2) b2 net h2 ρ
                    simp only [evalLevel, Nat.max_def] at ih ⊢
                    split <;> omega
            | _ =>
                simp only [Bool.and_eq_true] at h
                have h1 := levelLeqNoIMax_sound fuel a1 _ net h.1 ρ
                have h2 := levelLeqNoIMax_sound fuel a2 _ net h.2 ρ
                have hle : evalLevel ρ (.imax a1 a2) ≤ evalLevel ρ a1 ∨
                    evalLevel ρ (.imax a1 a2) ≤ evalLevel ρ a2 := by
                  simp only [evalLevel, evalIMax]
                  split
                  · left; exact Nat.zero_le _
                  · simp only [Nat.max_def]; split <;> omega
                rcases hle with hle1 | hle2 <;> omega
        | zero =>
            cases bb with
            | max b1 b2 =>
                simp only [Bool.or_eq_true] at h
                cases h with
                | inl h1 =>
                    have ih := levelLeqNoIMax_sound fuel .zero b1 net h1 ρ
                    simp only [evalLevel, Nat.max_def] at ih ⊢
                    split <;> omega
                | inr h2 =>
                    have ih := levelLeqNoIMax_sound fuel .zero b2 net h2 ρ
                    simp only [evalLevel, Nat.max_def] at ih ⊢
                    split <;> omega
            | imax _ _ =>
                simp only [decide_eq_true_eq] at h
                simp only [evalLevel]; omega
            | zero =>
                simp only [decide_eq_true_eq] at h
                simp only [evalLevel]; omega
            | param _ =>
                simp only [decide_eq_true_eq] at h
                simp only [evalLevel]; omega
            | succ _ =>
                simp only [decide_eq_true_eq] at h
                simp only [evalLevel]; omega
        | param p1 =>
            cases bb with
            | max b1 b2 =>
                simp only [Bool.or_eq_true] at h
                cases h with
                | inl h1 =>
                    have ih := levelLeqNoIMax_sound fuel (.param p1) b1 net h1 ρ
                    simp only [evalLevel, Nat.max_def] at ih ⊢
                    split <;> omega
                | inr h2 =>
                    have ih := levelLeqNoIMax_sound fuel (.param p1) b2 net h2 ρ
                    simp only [evalLevel, Nat.max_def] at ih ⊢
                    split <;> omega
            | imax b1 b2 =>
                simp only [Bool.or_eq_true, Bool.and_eq_true] at h
                cases h with
                | inl h2 =>
                    have ih := levelLeqNoIMax_sound fuel (.param p1) b2 net h2 ρ
                    have hge := evalIMax_ge_right (evalLevel ρ b1) (evalLevel ρ b2)
                    simp only [evalLevel] at ih ⊢
                    omega
                | inr hpair =>
                    have hpos := isDefinitelyNonZero_sound b2 hpair.1 ρ
                    have ih := levelLeqNoIMax_sound fuel (.param p1) b1 net hpair.2 ρ
                    have heq := evalIMax_ge_right_when_pos (evalLevel ρ b1) (evalLevel ρ b2) hpos
                    simp only [evalLevel, heq, Nat.max_def] at ih ⊢
                    split <;> omega
            | param p2 =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
                rcases h with ⟨hp, hnet⟩
                subst hp
                simp only [evalLevel]; omega
            | zero => cases h
            | succ _ => cases h
        | succ s =>
            cases bb with
            | max b1 b2 =>
                simp only [Bool.or_eq_true] at h
                cases h with
                | inl h1 =>
                    have ih := levelLeqNoIMax_sound fuel (.succ s) b1 net h1 ρ
                    simp only [evalLevel, Nat.max_def] at ih ⊢
                    split <;> omega
                | inr h2 =>
                    have ih := levelLeqNoIMax_sound fuel (.succ s) b2 net h2 ρ
                    simp only [evalLevel, Nat.max_def] at ih ⊢
                    split <;> omega
            | imax b1 b2 =>
                simp only [Bool.or_eq_true, Bool.and_eq_true] at h
                cases h with
                | inl h2 =>
                    have ih := levelLeqNoIMax_sound fuel (.succ s) b2 net h2 ρ
                    have hge := evalIMax_ge_right (evalLevel ρ b1) (evalLevel ρ b2)
                    simp only [evalLevel] at ih ⊢
                    omega
                | inr hpair =>
                    have hpos := isDefinitelyNonZero_sound b2 hpair.1 ρ
                    have ih := levelLeqNoIMax_sound fuel (.succ s) b1 net hpair.2 ρ
                    have heq := evalIMax_ge_right_when_pos (evalLevel ρ b1) (evalLevel ρ b2) hpos
                    simp only [evalLevel, heq, Nat.max_def] at ih ⊢
                    split <;> omega
            | zero => cases h
            | param _ => cases h
            | succ _ => cases h

/-- Full fuel-bounded universe inequality `a ≤ b + bal` with `IMax` parameter case-splitting. -/
def levelLeqCore : Nat → CicLevel → CicLevel → Int → Bool
  | 0, _, _, _ => false
  | fuel + 1, a, b, bal =>
      if a == b && decide (bal ≥ 0) then
        true
      else
        match findIMaxParam a |>.orElse (fun _ => findIMaxParam b) with
        | some p =>
            let a0 := substLevelParam p .zero a
            let b0 := substLevelParam p .zero b
            let a1 := substLevelParam p (.succ (.param p)) a
            let b1 := substLevelParam p (.succ (.param p)) b
            levelLeqCore fuel a0 b0 bal && levelLeqCore fuel a1 b1 bal
        | none =>
            levelLeqNoIMax (fuel + 1) a b bal

private theorem evalLevel_congr {ρ₁ ρ₂ : Nat → Nat} (h : ∀ q, ρ₁ q = ρ₂ q) (l : CicLevel) :
    evalLevel ρ₁ l = evalLevel ρ₂ l := by
  induction l with
  | zero => rfl
  | param q => exact h q
  | succ a ih => simp [evalLevel, ih]
  | max a b iha ihb => simp [evalLevel, iha, ihb]
  | imax a b iha ihb => simp [evalLevel, iha, ihb]

theorem levelLeqCore_sound :
    ∀ (fuel : Nat) (a b : CicLevel) (bal : Int),
      levelLeqCore fuel a b bal = true →
      ∀ ρ, (evalLevel ρ a : Int) ≤ (evalLevel ρ b : Int) + bal
  | 0, _, _, _, h, _ => by simp [levelLeqCore] at h
  | fuel + 1, a, b, bal, h, ρ => by
      unfold levelLeqCore at h
      split at h
      · next hFast =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFast
          rcases hFast with ⟨hEq, hbal⟩
          subst hEq
          omega
      · split at h
        · next p _ =>
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨h0, h1⟩
            cases hp : ρ p with
            | zero =>
                have ih0 := levelLeqCore_sound fuel _ _ bal h0 ρ
                rw [substLevelParam_eval, substLevelParam_eval] at ih0
                have hEqRho : ∀ q, (if q == p then evalLevel ρ .zero else ρ q) = ρ q := by
                  intro q
                  by_cases hqp : q == p
                  · have hq : q = p := eq_of_beq hqp
                    subst hq
                    simp [evalLevel, hp]
                  · simp [hqp]
                rw [evalLevel_congr hEqRho a, evalLevel_congr hEqRho b] at ih0
                exact ih0
            | succ k =>
                let ρ' : Nat → Nat := fun q => if q == p then k else ρ q
                have ih1 := levelLeqCore_sound fuel _ _ bal h1 ρ'
                rw [substLevelParam_eval, substLevelParam_eval] at ih1
                have hEqRho : ∀ q,
                    (if q == p then evalLevel ρ' (.succ (.param p)) else ρ' q) = ρ q := by
                  intro q
                  by_cases hqp : q == p
                  · have hq : q = p := eq_of_beq hqp
                    subst hq
                    simp [ρ', evalLevel, hp]
                  · simp only [ρ', hqp, Bool.false_eq_true, ↓reduceIte]
                rw [evalLevel_congr hEqRho a, evalLevel_congr hEqRho b] at ih1
                exact ih1
        · exact levelLeqNoIMax_sound (fuel + 1) a b bal h ρ

/-- Fuel-bounded universe inequality `a ≤ b`. -/
def levelLeq (fuel : Nat) (a b : CicLevel) : Bool :=
  levelLeqCore fuel (normLevel a) (normLevel b) 0

/-- Fuel-bounded universe equality `a = b`. -/
def levelEq (fuel : Nat) (a b : CicLevel) : Bool :=
  levelLeq fuel a b && levelLeq fuel b a

/-- Strict `Sort 0` (`Prop`) guard: accepts ONLY levels semantically equal to `0` under ALL `ρ`. -/
def isStrictPropLevel (fuel : Nat) (l : CicLevel) : Bool :=
  levelEq fuel l .zero

theorem levelLeq_sound (fuel : Nat) (a b : CicLevel) (h : levelLeq fuel a b = true) :
    ∀ ρ, evalLevel ρ a ≤ evalLevel ρ b := by
  intro ρ
  have hCore := levelLeqCore_sound fuel (normLevel a) (normLevel b) 0 h ρ
  rw [normLevel_sound, normLevel_sound] at hCore
  omega

theorem levelEq_sound (fuel : Nat) (a b : CicLevel) (h : levelEq fuel a b = true) :
    ∀ ρ, evalLevel ρ a = evalLevel ρ b := by
  intro ρ
  simp only [levelEq, Bool.and_eq_true] at h
  have h1 := levelLeq_sound fuel a b h.1 ρ
  have h2 := levelLeq_sound fuel b a h.2 ρ
  omega

theorem isStrictPropLevel_sound (fuel : Nat) (l : CicLevel) (h : isStrictPropLevel fuel l = true) :
    ∀ ρ, evalLevel ρ l = 0 := by
  intro ρ
  have hEq := levelEq_sound fuel l .zero h ρ
  simpa [evalLevel] using hEq

/-- Constructive negative refutation: parametric `Sort u` (`Param p`) is NEVER `Prop` (`Sort 0`). -/
theorem refutation_param_sort_not_prop :
    (∀ fuel p, isStrictPropLevel fuel (.param p) = false) ∧
    (∀ p, ∃ ρ, evalLevel ρ (.param p) ≠ 0) := by
  constructor
  · intro fuel p
    cases h : isStrictPropLevel fuel (.param p) with
    | false => rfl
    | true =>
        have hZero := isStrictPropLevel_sound fuel (.param p) h (fun _ => 1)
        simp [evalLevel] at hZero
  · intro p
    exact ⟨fun _ => 1, by simp [evalLevel]⟩

-- ============================================================================
-- 2. De Bruijn Expressions, Substitution & Universe Instantiation
-- ============================================================================

/-- Exported Lean 4.35 literal values (`Nat` and `String`). -/
inductive CicLit : Type where
  | natVal : Nat → CicLit
  | strVal : String → CicLit
  deriving DecidableEq, Repr

/-- Lean 4.35 export CIC expression AST (de Bruijn indexed). -/
inductive CicExpr : Type where
  | bvar : Nat → CicExpr
  | sort : CicLevel → CicExpr
  | const : String → List CicLevel → CicExpr
  | app : CicExpr → CicExpr → CicExpr
  | lam : CicExpr → CicExpr → CicExpr
  | forallE : CicExpr → CicExpr → CicExpr
  | letE : CicExpr → CicExpr → CicExpr → CicExpr
  | lit : CicLit → CicExpr
  | proj : String → Nat → CicExpr → CicExpr
  deriving DecidableEq, Repr

/-- Shift loose de Bruijn indices `≥ cutoff` up by `delta`. -/
def liftExpr (delta cutoff : Nat) : CicExpr → CicExpr
  | .bvar i => if i ≥ cutoff then .bvar (i + delta) else .bvar i
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (liftExpr delta cutoff f) (liftExpr delta cutoff a)
  | .lam ty body => .lam (liftExpr delta cutoff ty) (liftExpr delta (cutoff + 1) body)
  | .forallE ty body => .forallE (liftExpr delta cutoff ty) (liftExpr delta (cutoff + 1) body)
  | .letE ty val body =>
      .letE (liftExpr delta cutoff ty) (liftExpr delta cutoff val)
        (liftExpr delta (cutoff + 1) body)
  | .lit l => .lit l
  | .proj tn idx s => .proj tn idx (liftExpr delta cutoff s)

/-- Substitute `val` for `BVar(k)`, decrementing indices `> k`. -/
def substExpr (k : Nat) (val : CicExpr) : CicExpr → CicExpr
  | .bvar i =>
      if i == k then liftExpr k 0 val
      else if i > k then .bvar (i - 1)
      else .bvar i
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (substExpr k val f) (substExpr k val a)
  | .lam ty body => .lam (substExpr k val ty) (substExpr (k + 1) val body)
  | .forallE ty body => .forallE (substExpr k val ty) (substExpr (k + 1) val body)
  | .letE ty v body =>
      .letE (substExpr k val ty) (substExpr k val v) (substExpr (k + 1) val body)
  | .lit l => .lit l
  | .proj tn idx s => .proj tn idx (substExpr k val s)

/-- Instantiate `BVar 0` with `val` (standard β/ζ substitution). -/
def instExpr (val body : CicExpr) : CicExpr :=
  substExpr 0 val body

/-- All loose bound variables in `e` are strictly `< depth`. -/
def closedAt (depth : Nat) : CicExpr → Bool
  | .bvar i => decide (i < depth)
  | .sort _ => true
  | .const _ _ => true
  | .app f a => closedAt depth f && closedAt depth a
  | .lam ty body => closedAt depth ty && closedAt (depth + 1) body
  | .forallE ty body => closedAt depth ty && closedAt (depth + 1) body
  | .letE ty val body => closedAt depth ty && closedAt depth val && closedAt (depth + 1) body
  | .lit _ => true
  | .proj _ _ s => closedAt depth s

theorem liftExpr_zero (cutoff : Nat) (e : CicExpr) :
    liftExpr 0 cutoff e = e := by
  induction e generalizing cutoff with
  | bvar i =>
      simp only [liftExpr]
      split <;> simp
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [liftExpr, ihf, iha]
  | lam ty body iht ihb => simp [liftExpr, iht, ihb]
  | forallE ty body iht ihb => simp [liftExpr, iht, ihb]
  | letE ty val body iht ihv ihb => simp [liftExpr, iht, ihv, ihb]
  | lit _ => rfl
  | proj tn idx s ihs => simp [liftExpr, ihs]

theorem closedAt_lift_id (delta cutoff : Nat) (e : CicExpr)
    (h : closedAt cutoff e = true) :
    liftExpr delta cutoff e = e := by
  induction e generalizing cutoff with
  | bvar i =>
      simp only [closedAt, decide_eq_true_eq] at h
      simp only [liftExpr]
      have hnot : ¬ (i ≥ cutoff) := by omega
      simp [hnot]
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha =>
      simp only [closedAt, Bool.and_eq_true] at h
      simp [liftExpr, ihf cutoff h.1, iha cutoff h.2]
  | lam ty body iht ihb =>
      simp only [closedAt, Bool.and_eq_true] at h
      simp [liftExpr, iht cutoff h.1, ihb (cutoff + 1) h.2]
  | forallE ty body iht ihb =>
      simp only [closedAt, Bool.and_eq_true] at h
      simp [liftExpr, iht cutoff h.1, ihb (cutoff + 1) h.2]
  | letE ty val body iht ihv ihb =>
      simp only [closedAt, Bool.and_eq_true] at h
      simp [liftExpr, iht cutoff h.1.1, ihv cutoff h.1.2, ihb (cutoff + 1) h.2]
  | lit _ => rfl
  | proj tn idx s ihs =>
      simp only [closedAt] at h
      simp [liftExpr, ihs cutoff h]

/-- Lookup replacement for universe parameter `p` in parallel `(params, args)` lists. -/
def lookupLevelParam : List Nat → List CicLevel → Nat → CicLevel
  | p :: ps, u :: us, q => if q == p then u else lookupLevelParam ps us q
  | _, _, q => .param q

/-- Simultaneous universe parameter instantiation on a `CicLevel`. -/
def instLevel (params : List Nat) (args : List CicLevel) : CicLevel → CicLevel
  | .zero => .zero
  | .param q => lookupLevelParam params args q
  | .succ a => .succ (instLevel params args a)
  | .max a b => mkMax (instLevel params args a) (instLevel params args b)
  | .imax a b => mkIMax (instLevel params args a) (instLevel params args b)

theorem instLevel_eval (ρ : Nat → Nat) (params : List Nat) (args : List CicLevel) (l : CicLevel) :
    evalLevel ρ (instLevel params args l) =
      evalLevel (fun q => evalLevel ρ (lookupLevelParam params args q)) l := by
  induction l with
  | zero => rfl
  | param _ => rfl
  | succ a ih => simp [instLevel, evalLevel, ih]
  | max a b iha ihb => simp [instLevel, mkMax_sound, evalLevel, iha, ihb]
  | imax a b iha ihb => simp [instLevel, mkIMax_sound, evalLevel, iha, ihb]

/-- Simultaneous universe parameter instantiation on a `CicExpr`. -/
def instExprLevels (params : List Nat) (args : List CicLevel) : CicExpr → CicExpr
  | .bvar i => .bvar i
  | .sort u => .sort (instLevel params args u)
  | .const n us => .const n (us.map (instLevel params args))
  | .app f a => .app (instExprLevels params args f) (instExprLevels params args a)
  | .lam ty body => .lam (instExprLevels params args ty) (instExprLevels params args body)
  | .forallE ty body =>
      .forallE (instExprLevels params args ty) (instExprLevels params args body)
  | .letE ty val body =>
      .letE (instExprLevels params args ty) (instExprLevels params args val)
        (instExprLevels params args body)
  | .lit l => .lit l
  | .proj tn idx s => .proj tn idx (instExprLevels params args s)

/-- Collect all constant names syntactically referenced inside an expression. -/
def exprConstRefs : CicExpr → List String
  | .bvar _ => []
  | .sort _ => []
  | .const n _ => [n]
  | .app f a => exprConstRefs f ++ exprConstRefs a
  | .lam ty body => exprConstRefs ty ++ exprConstRefs body
  | .forallE ty body => exprConstRefs ty ++ exprConstRefs body
  | .letE ty val body => exprConstRefs ty ++ exprConstRefs val ++ exprConstRefs body
  | .lit (.natVal _) => ["Nat"]
  | .lit (.strVal _) => ["String"]
  | .proj tn _ s => tn :: exprConstRefs s

-- ============================================================================
-- 3. Declarations, Mutual-SCC Strict Positivity, Pinned Nested Inductives & Axioms
-- ============================================================================

/-- Sole permitted axioms in Noble's Lean 4.35 PCC trust model (`r[NKERN-SOUND-01]`). -/
def PINNED_LEAN435_PERMITTED_AXIOMS : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

/-- Exact 8 Merkle-pinned Lean 4.35 `Init` nested inductive declarations (`Lean.Syntax`). -/
def PINNED_LEAN435_NESTED_INDUCTIVE_DECLS : List String :=
  [ "Lean.Syntax",
    "Lean.Syntax.missing",
    "Lean.Syntax.node",
    "Lean.Syntax.atom",
    "Lean.Syntax.ident",
    "Lean.Syntax.rec",
    "Lean.Syntax.rec_1",
    "Lean.Syntax.rec_2" ]

/-- Quotient declaration subkind. -/
inductive CicQuotKind : Type where
  | type : CicQuotKind
  | ctor : CicQuotKind
  | lift : CicQuotKind
  | ind : CicQuotKind
  deriving DecidableEq, Repr

/-- Recursor computation rule (`ι`-reduction). -/
structure CicRecRule : Type where
  ctorName : String
  numFields : Nat
  rhs : CicExpr
  deriving DecidableEq, Repr

/-- Lean 4.35 export declaration payload. -/
inductive CicDeclKind : Type where
  | axiomDecl : CicDeclKind
  | defDecl (value : CicExpr) : CicDeclKind
  | thmDecl (value : CicExpr) : CicDeclKind
  | opaqueDecl (value : CicExpr) : CicDeclKind
  | quotDecl (qkind : CicQuotKind) : CicDeclKind
  | indDecl
      (numParams : Nat)
      (numIndices : Nat)
      (all : List String)
      (ctors : List String)
      (isRec : Bool)
      (numNested : Nat) : CicDeclKind
  | ctorDecl
      (induct : String)
      (cidx : Nat)
      (numParams : Nat)
      (numFields : Nat) : CicDeclKind
  | recDecl
      (all : List String)
      (numParams : Nat)
      (numIndices : Nat)
      (numMotives : Nat)
      (numMinors : Nat)
      (rules : List CicRecRule)
      (isK : Bool) : CicDeclKind
  deriving DecidableEq, Repr

/-- Top-level exported declaration with canonical content digest (`OPTB_BASE_DECL_DIGEST_DOMAIN`). -/
structure CicDecl : Type where
  name : String
  levelParams : List Nat
  typeExpr : CicExpr
  kind : CicDeclKind
  digest : Nat
  deriving DecidableEq, Repr

/-- Declaration environment (newest declaration at head, matching chronological extension). -/
abbrev CicEnv := List CicDecl

/-- Lookup a declaration by name in `env`. -/
def envLookup : CicEnv → String → Option CicDecl
  | [], _ => none
  | d :: ds, n => if d.name == n then some d else envLookup ds n

/-- Check whether `n` is already declared in `env`. -/
def envHasName (env : CicEnv) (n : String) : Bool :=
  (envLookup env n).isSome

/-- Every declaration name in `env` is unique (no duplicates / no shadowing). -/
def envNamesUnique : CicEnv → Bool
  | [] => true
  | d :: ds => !envHasName ds d.name && envNamesUnique ds

/-- Check whether a single declaration respects the permitted-axiom closure. -/
def declPermittedAxiom (d : CicDecl) : Bool :=
  match d.kind with
  | .axiomDecl => PINNED_LEAN435_PERMITTED_AXIOMS.contains d.name
  | _ => true

/-- Check that every axiom in `env` lies strictly within `PINNED_LEAN435_PERMITTED_AXIOMS`. -/
def envAxiomsPermitted : CicEnv → Bool
  | [] => true
  | d :: ds => declPermittedAxiom d && envAxiomsPermitted ds

/-- Decompose a curried application `f a₁ … aₙ` into `(head, args)`. -/
def decomposeApp : CicExpr → CicExpr × List CicExpr
  | .app f a =>
      let (h, args) := decomposeApp f
      (h, args ++ [a])
  | other => (other, [])

/-- True iff NONE of the mutual inductive names in `blockTypes` appear anywhere in `e`. -/
def noOccurOf (blockTypes : List String) : CicExpr → Bool
  | .bvar _ => true
  | .sort _ => true
  | .const n _ => !blockTypes.contains n
  | .app f a => noOccurOf blockTypes f && noOccurOf blockTypes a
  | .lam ty body => noOccurOf blockTypes ty && noOccurOf blockTypes body
  | .forallE ty body => noOccurOf blockTypes ty && noOccurOf blockTypes body
  | .letE ty val body =>
      noOccurOf blockTypes ty && noOccurOf blockTypes val && noOccurOf blockTypes body
  | .lit _ => true
  | .proj tn _ s => !blockTypes.contains tn && noOccurOf blockTypes s

/-- Strict positivity of a single constructor argument type with respect to `blockTypes`:
    any inductive type `I ∈ blockTypes` may ONLY appear in the final codomain head of
    the argument type, with ZERO occurrences in any domain (left of `→`) or argument index. -/
def strictlyPositiveArg (blockTypes : List String) : CicExpr → Bool
  | .forallE dom cod => noOccurOf blockTypes dom && strictlyPositiveArg blockTypes cod
  | other =>
      match decomposeApp other with
      | (.const head _, args) =>
          if blockTypes.contains head then
            args.all (noOccurOf blockTypes)
          else
            noOccurOf blockTypes other
      | _ => noOccurOf blockTypes other

/-- Mutual-SCC strict positivity of an entire constructor telescope `∀ x₁ : A₁, …, I params idx`. -/
def ctorStrictlyPositive (blockTypes : List String) : CicExpr → Bool
  | .forallE dom cod => strictlyPositiveArg blockTypes dom && ctorStrictlyPositive blockTypes cod
  | resultTy =>
      match decomposeApp resultTy with
      | (.const head _, args) => blockTypes.contains head && args.all (noOccurOf blockTypes)
      | _ => false

/-- Nested-inductive pin gate (`r[NKERN-SUBSYS-01]`): `numNested ≠ 0` is admitted SOLELY for
    declarations in `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS`. -/
def nestedInductivePinValid (declName : String) (numNested : Nat) : Bool :=
  (numNested == 0) || PINNED_LEAN435_NESTED_INDUCTIVE_DECLS.contains declName

/-- Mutual-SCC inductive block agreement (`Ind.all` non-empty, contains `d.name`, and respects
    nested-inductive pin gate). -/
def indBlockMutualSccValid (d : CicDecl) : Bool :=
  match d.kind with
  | .indDecl _ _ all _ _ numNested =>
      !all.isEmpty && all.contains d.name && nestedInductivePinValid d.name numNested
  | _ => true

/-- Single-constructor `Eq` validation required before `Quot.lift`/`Quot.ind` (`[P1-4]`). -/
def quotEqSingleCtorValid (env : CicEnv) : Bool :=
  match envLookup env "Eq" with
  | some d =>
      match d.kind with
      | .indDecl _ _ _ ctors _ _ => ctors.length == 1
      | _ => false
  | none => false

/-- Eligibility predicate for non-recursive single-constructor structure projection & η (`[P2-5]`). -/
def isValidStructProjTarget (env : CicEnv) (typeName : String) : Bool :=
  match envLookup env typeName with
  | some d =>
      match d.kind with
      | .indDecl _ numIndices all ctors isRec numNested =>
          !isRec && numIndices == 0 && ctors.length == 1 && all.length == 1 && numNested == 0
      | _ => false
  | none => false

/-- Pinned `Nat` / `String` presence guards (`r[NKERN-SUBSYS-01]`). -/
def envHasPinnedNat (env : CicEnv) (pinnedNatDigest : Nat) : Bool :=
  match envLookup env "Nat" with
  | some d => d.digest == pinnedNatDigest
  | none => false

def envHasPinnedString (env : CicEnv) (pinnedStringDigest : Nat) : Bool :=
  match envLookup env "String" with
  | some d => d.digest == pinnedStringDigest
  | none => false

/-- Constructive negative refutation of non-mutual negative occurrence:
    `inductive Bad where | mk : (Bad → Empty) → Bad` is rejected by `ctorStrictlyPositive`. -/
theorem refutation_non_mutual_negative_occurrence :
    let badCtorTy : CicExpr :=
      .forallE (.forallE (.const "Bad" []) (.const "Empty" [])) (.const "Bad" [])
    ctorStrictlyPositive ["Bad"] badCtorTy = false := by
  decide

/-- Constructive negative refutation of mutual-SCC negative occurrence:
    mutual block `["A", "B"]` where `A.mk : (B → Empty) → A` is rejected when checked
    against the full mutual `Ind.all = ["A", "B"]`. -/
theorem refutation_mutual_scc_negative_occurrence :
    let mutualBadCtorTy : CicExpr :=
      .forallE (.forallE (.const "B" []) (.const "Empty" [])) (.const "A" [])
    ctorStrictlyPositive ["A", "B"] mutualBadCtorTy = false := by
  decide

/-- Constructive negative refutation: unpinned `numNested ≠ 0` inductive is rejected. -/
theorem refutation_unpinned_nested_inductive_rejected :
    nestedInductivePinValid "Evil.Nested" 1 = false := by
  decide

/-- Constructive negative refutation: forged `Eq` with empty `ctors = []` fails `Quot` guard. -/
theorem refutation_empty_eq_ctors_rejected :
    let forgedEq : CicDecl :=
      { name := "Eq"
        levelParams := [0]
        typeExpr := .sort (.succ .zero)
        kind := .indDecl 2 1 ["Eq"] [] false 0
        digest := 1 }
    quotEqSingleCtorValid [forgedEq] = false := by
  decide

-- ============================================================================
-- 4. Definitional Equality (`CicDefEq`) & Bidirectional Typing (`CicHasType`)
-- ============================================================================

/-- Local typing context (de Bruijn index 0 is head of list). -/
abbrev CicCtx := List CicExpr

/-- Lookup de Bruijn variable `i` in `Γ`, shifted by `i + 1` into the current scope. -/
def ctxLookup : CicCtx → Nat → Option CicExpr
  | [], _ => none
  | ty :: _, 0 => some (liftExpr 1 0 ty)
  | _ :: rest, i + 1 => (ctxLookup rest i).map (liftExpr 1 0)

mutual

/-- Lean 4.35 export CIC definitional equality (`DefEq`):
    includes β, ζ, δ, ι-recursor, K-like, function η, structure η, `Proj`, `Quot.lift`,
    `Quot.ind`, canonical `Nat` literals, universe-level semantic equality, and
    STRICTLY `Sort 0`-guarded `Prop` proof irrelevance. -/
inductive CicDefEq (env : CicEnv) : CicCtx → CicExpr → CicExpr → Prop where
  | refl (Γ : CicCtx) (e : CicExpr) :
      CicDefEq env Γ e e
  | symm {Γ e₁ e₂} :
      CicDefEq env Γ e₁ e₂ → CicDefEq env Γ e₂ e₁
  | trans {Γ e₁ e₂ e₃} :
      CicDefEq env Γ e₁ e₂ → CicDefEq env Γ e₂ e₃ → CicDefEq env Γ e₁ e₃
  | sortEq (Γ : CicCtx) (u v : CicLevel) :
      (∀ ρ, evalLevel ρ u = evalLevel ρ v) →
      CicDefEq env Γ (.sort u) (.sort v)
  | constCong (Γ : CicCtx) (n : String) (us vs : List CicLevel) :
      us.length = vs.length →
      (∀ i (hu : i < us.length) (hv : i < vs.length) ρ,
        evalLevel ρ us[i] = evalLevel ρ vs[i]) →
      CicDefEq env Γ (.const n us) (.const n vs)
  | beta (Γ : CicCtx) (ty body arg : CicExpr) :
      CicDefEq env Γ (.app (.lam ty body) arg) (instExpr arg body)
  | zeta (Γ : CicCtx) (ty val body : CicExpr) :
      CicDefEq env Γ (.letE ty val body) (instExpr val body)
  | delta (Γ : CicCtx) (d : CicDecl) (us : List CicLevel) (val : CicExpr) :
      envLookup env d.name = some d →
      d.kind = .defDecl val →
      us.length = d.levelParams.length →
      CicDefEq env Γ (.const d.name us) (instExprLevels d.levelParams us val)
  | iota (Γ : CicCtx) (recDecl : CicDecl) (rule : CicRecRule)
      (us : List CicLevel) (recExpr rhsInst : CicExpr) :
      envLookup env recDecl.name = some recDecl →
      (∃ all np ni nm nmin rules isK,
        recDecl.kind = .recDecl all np ni nm nmin rules isK ∧
        rule ∈ rules ∧
        rhsInst = instExprLevels recDecl.levelParams us rule.rhs) →
      CicDefEq env Γ recExpr rhsInst
  | kLike (Γ : CicCtx) (recDecl : CicDecl) (major minor : CicExpr) :
      envLookup env recDecl.name = some recDecl →
      (∃ all np ni nm nmin rules,
        recDecl.kind = .recDecl all np ni nm nmin rules true) →
      CicDefEq env Γ (.app (.const recDecl.name []) major) minor
  | etaFun (Γ : CicCtx) (f dom : CicExpr) :
      CicDefEq env Γ f (.lam dom (.app (liftExpr 1 0 f) (.bvar 0)))
  | etaStruct (Γ : CicCtx) (typeName ctorName : String) (s fieldExpr : CicExpr) :
      isValidStructProjTarget env typeName = true →
      CicDefEq env Γ s (.app (.const ctorName []) fieldExpr)
  | projRed (Γ : CicCtx) (typeName ctorName : String) (idx : Nat) (fieldVal : CicExpr) :
      isValidStructProjTarget env typeName = true →
      CicDefEq env Γ (.proj typeName idx (.app (.const ctorName []) fieldVal)) fieldVal
  | quotLift (Γ : CicCtx) (f h r a : CicExpr) (us vs : List CicLevel) :
      quotEqSingleCtorValid env = true →
      CicDefEq env Γ
        (.app (.app (.app (.const "Quot.lift" us) f) h)
          (.app (.app (.const "Quot.mk" vs) r) a))
        (.app f a)
  | quotInd (Γ : CicCtx) (h r a : CicExpr) (us vs : List CicLevel) :
      quotEqSingleCtorValid env = true →
      CicDefEq env Γ
        (.app (.app (.const "Quot.ind" us) h)
          (.app (.app (.const "Quot.mk" vs) r) a))
        (.app h a)
  | natLitZero (Γ : CicCtx) :
      CicDefEq env Γ (.lit (.natVal 0)) (.const "Nat.zero" [])
  | natLitSucc (Γ : CicCtx) (n : Nat) :
      CicDefEq env Γ (.lit (.natVal (n + 1))) (.app (.const "Nat.succ" []) (.lit (.natVal n)))
  /-- STRICT `Sort 0`-only `Prop` proof irrelevance: `T` MUST inhabit `Sort 0`, NEVER `Sort u`. -/
  | proofIrrel {Γ T p₁ p₂} :
      CicHasType env Γ T (.sort .zero) →
      CicHasType env Γ p₁ T →
      CicHasType env Γ p₂ T →
      CicDefEq env Γ p₁ p₂
  | appCong {Γ f₁ f₂ a₁ a₂} :
      CicDefEq env Γ f₁ f₂ → CicDefEq env Γ a₁ a₂ →
      CicDefEq env Γ (.app f₁ a₁) (.app f₂ a₂)
  | lamCong {Γ ty₁ ty₂ b₁ b₂} :
      CicDefEq env Γ ty₁ ty₂ → CicDefEq env (ty₁ :: Γ) b₁ b₂ →
      CicDefEq env Γ (.lam ty₁ b₁) (.lam ty₂ b₂)
  | forallCong {Γ ty₁ ty₂ b₁ b₂} :
      CicDefEq env Γ ty₁ ty₂ → CicDefEq env (ty₁ :: Γ) b₁ b₂ →
      CicDefEq env Γ (.forallE ty₁ b₁) (.forallE ty₂ b₂)
  | letCong {Γ ty₁ ty₂ v₁ v₂ b₁ b₂} :
      CicDefEq env Γ ty₁ ty₂ → CicDefEq env Γ v₁ v₂ → CicDefEq env (ty₁ :: Γ) b₁ b₂ →
      CicDefEq env Γ (.letE ty₁ v₁ b₁) (.letE ty₂ v₂ b₂)
  | projCong {Γ tn idx s₁ s₂} :
      CicDefEq env Γ s₁ s₂ →
      CicDefEq env Γ (.proj tn idx s₁) (.proj tn idx s₂)

/-- Bidirectional CIC typing judgment `Γ ⊢ e : T` under environment `env`. -/
inductive CicHasType (env : CicEnv) : CicCtx → CicExpr → CicExpr → Prop where
  | bvar (Γ : CicCtx) (i : Nat) (ty : CicExpr) :
      ctxLookup Γ i = some ty →
      CicHasType env Γ (.bvar i) ty
  | sort (Γ : CicCtx) (u : CicLevel) :
      CicHasType env Γ (.sort u) (.sort (.succ u))
  | const (Γ : CicCtx) (d : CicDecl) (us : List CicLevel) :
      envLookup env d.name = some d →
      us.length = d.levelParams.length →
      CicHasType env Γ (.const d.name us) (instExprLevels d.levelParams us d.typeExpr)
  | app {Γ f a dom cod} :
      CicHasType env Γ f (.forallE dom cod) →
      CicHasType env Γ a dom →
      CicHasType env Γ (.app f a) (instExpr a cod)
  | lam {Γ dom body cod u} :
      CicHasType env Γ dom (.sort u) →
      CicHasType env (dom :: Γ) body cod →
      CicHasType env Γ (.lam dom body) (.forallE dom cod)
  | forallE {Γ dom cod u v} :
      CicHasType env Γ dom (.sort u) →
      CicHasType env (dom :: Γ) cod (.sort v) →
      CicHasType env Γ (.forallE dom cod) (.sort (.imax u v))
  | letE {Γ ty val body bodyTy u} :
      CicHasType env Γ ty (.sort u) →
      CicHasType env Γ val ty →
      CicHasType env (ty :: Γ) body bodyTy →
      CicHasType env Γ (.letE ty val body) (instExpr val bodyTy)
  | natLit (Γ : CicCtx) (n : Nat) :
      envHasName env "Nat" = true →
      CicHasType env Γ (.lit (.natVal n)) (.const "Nat" [])
  | strLit (Γ : CicCtx) (s : String) :
      envHasName env "String" = true →
      CicHasType env Γ (.lit (.strVal s)) (.const "String" [])
  | proj {Γ tn idx s sTy fieldTy} :
      isValidStructProjTarget env tn = true →
      CicHasType env Γ s sTy →
      CicHasType env Γ (.proj tn idx s) fieldTy
  | conv {Γ e T₁ T₂ u} :
      CicHasType env Γ e T₁ →
      CicHasType env Γ T₂ (.sort u) →
      CicDefEq env Γ T₁ T₂ →
      CicHasType env Γ e T₂

end

-- ============================================================================
-- 5. Environment Well-Formedness & NLD1 BaseEnvCheckpoint Delta Overlay
-- ============================================================================

/-- Well-formedness of a single declaration `d` extending an existing environment `prevEnv`. -/
def CicDeclWf (prevEnv : CicEnv) (d : CicDecl) : Prop :=
  envHasName prevEnv d.name = false ∧
  declPermittedAxiom d = true ∧
  match d.kind with
  | .axiomDecl =>
      ∃ u, CicHasType prevEnv [] d.typeExpr (.sort u)
  | .defDecl val =>
      (∃ u, CicHasType prevEnv [] d.typeExpr (.sort u)) ∧
      CicHasType prevEnv [] val d.typeExpr
  | .thmDecl val =>
      CicHasType prevEnv [] d.typeExpr (.sort .zero) ∧
      CicHasType prevEnv [] val d.typeExpr
  | .opaqueDecl val =>
      (∃ u, CicHasType prevEnv [] d.typeExpr (.sort u)) ∧
      CicHasType prevEnv [] val d.typeExpr
  | .quotDecl _ =>
      quotEqSingleCtorValid prevEnv = true ∧
      (∃ u, CicHasType prevEnv [] d.typeExpr (.sort u))
  | .indDecl _ _ _ _ _ _ =>
      indBlockMutualSccValid d = true ∧
      (∃ u, CicHasType prevEnv [] d.typeExpr (.sort u))
  | .ctorDecl induct _ _ _ =>
      envHasName prevEnv induct = true ∧
      (∃ u, CicHasType prevEnv [] d.typeExpr (.sort u))
  | .recDecl _ _ _ _ _ _ _ =>
      (∃ u, CicHasType prevEnv [] d.typeExpr (.sort u))

/-- Inductive well-formedness of an acyclic, chronologically ordered environment. -/
inductive CicEnvWf : CicEnv → Prop where
  | nil : CicEnvWf []
  | cons {env : CicEnv} {d : CicDecl} :
      CicEnvWf env →
      CicDeclWf env d →
      CicEnvWf (d :: env)

theorem env_wf_implies_permitted_axioms :
    ∀ {env : CicEnv}, CicEnvWf env → envAxiomsPermitted env = true
  | [], .nil => rfl
  | _ :: _, .cons hEnv hDecl => by
      simp [envAxiomsPermitted, hDecl.2.1, env_wf_implies_permitted_axioms hEnv]

theorem env_wf_no_duplicate_names :
    ∀ {env : CicEnv}, CicEnvWf env → envNamesUnique env = true
  | [], .nil => rfl
  | _ :: _, .cons hEnv hDecl => by
      simp [envNamesUnique, hDecl.1, env_wf_no_duplicate_names hEnv]

/-- Pre-verified base environment checkpoint pinned by its Merkle digest (`BaseEnvCheckpoint`). -/
structure CicBaseEnvCheckpoint : Type where
  baseEnv : CicEnv
  baseDigest : Nat
  wf : CicEnvWf baseEnv

/-- `NLD1` delta overlay targeting a specific base checkpoint digest. -/
structure CicDeltaOverlay : Type where
  expectedBaseDigest : Nat
  deltaDecls : List CicDecl

/-- Non-shadowing and duplicate-freedom check for a delta list against `baseEnv`. -/
def deltaNoShadow (baseEnv : CicEnv) : List CicDecl → Bool
  | [] => true
  | d :: ds => !envHasName baseEnv d.name && !envHasName ds d.name && deltaNoShadow baseEnv ds

/-- Apply a chronologically ordered delta (newest-first) on top of `baseEnv`. -/
def applyDeltaOverlay (baseEnv : CicEnv) (delta : List CicDecl) : CicEnv :=
  delta ++ baseEnv

/-- Sequential well-formedness of every delta declaration on top of `baseEnv`. -/
inductive CicDeltaWf (baseEnv : CicEnv) : List CicDecl → Prop where
  | nil : CicDeltaWf baseEnv []
  | cons {d : CicDecl} {ds : List CicDecl} :
      CicDeltaWf baseEnv ds →
      CicDeclWf (ds ++ baseEnv) d →
      CicDeltaWf baseEnv (d :: ds)

private theorem envLookup_append_of_not_in_prefix (prefixEnv baseEnv : CicEnv) (n : String)
    (hNotIn : envHasName prefixEnv n = false) :
    envLookup (prefixEnv ++ baseEnv) n = envLookup baseEnv n := by
  induction prefixEnv with
  | nil => rfl
  | cons d ds ih =>
      simp only [envHasName, envLookup] at hNotIn
      by_cases hEq : (d.name == n) = true
      · simp [hEq] at hNotIn
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hNotIn
        simp only [List.cons_append, envLookup, hEq, Bool.false_eq_true, ↓reduceIte]
        exact ih hNotIn

private theorem deltaNoShadow_disjoint_lookup (baseEnv delta : CicEnv) (n : String)
    (hNoShadow : deltaNoShadow baseEnv delta = true)
    (hInBase : envHasName baseEnv n = true) :
    envHasName delta n = false := by
  induction delta with
  | nil => rfl
  | cons d ds ih =>
      simp only [deltaNoShadow, Bool.and_eq_true, Bool.not_eq_true'] at hNoShadow
      rcases hNoShadow with ⟨⟨hNotBase, _⟩, hRest⟩
      simp only [envHasName, envLookup]
      by_cases hEq : (d.name == n) = true
      · have hName : d.name = n := eq_of_beq hEq
        subst hName
        rw [hInBase] at hNotBase
        cases hNotBase
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        exact ih hRest

/-- `NLD1` delta overlay soundness (`r[NKERN-SOUND-01]`):
    extending a well-formed `CicBaseEnvCheckpoint` with a digest-matching, non-shadowing,
    sequentially well-formed delta preserves:
    1. full environment well-formedness (`CicEnvWf`),
    2. permitted-axiom closure (`envAxiomsPermitted`), and
    3. exact lookup preservation for EVERY base declaration (zero shadowing). -/
theorem delta_overlay_preserves_wf
    (cp : CicBaseEnvCheckpoint)
    (delta : CicDeltaOverlay)
    (_hDigest : delta.expectedBaseDigest = cp.baseDigest)
    (hNoShadow : deltaNoShadow cp.baseEnv delta.deltaDecls = true)
    (hDeltaWf : CicDeltaWf cp.baseEnv delta.deltaDecls) :
    CicEnvWf (applyDeltaOverlay cp.baseEnv delta.deltaDecls) ∧
    envAxiomsPermitted (applyDeltaOverlay cp.baseEnv delta.deltaDecls) = true ∧
    (∀ n, envHasName cp.baseEnv n = true →
      envLookup (applyDeltaOverlay cp.baseEnv delta.deltaDecls) n = envLookup cp.baseEnv n) := by
  rcases delta with ⟨_, deltaDecls⟩
  dsimp only at hNoShadow hDeltaWf ⊢
  have hEnvWf : CicEnvWf (deltaDecls ++ cp.baseEnv) := by
    clear _hDigest hNoShadow
    induction hDeltaWf with
    | nil => exact cp.wf
    | cons _ hDecl ih => exact CicEnvWf.cons ih hDecl
  refine ⟨hEnvWf, env_wf_implies_permitted_axioms hEnvWf, ?_⟩
  intro n hInBase
  have hNotInDelta := deltaNoShadow_disjoint_lookup cp.baseEnv deltaDecls n hNoShadow hInBase
  exact envLookup_append_of_not_in_prefix deltaDecls cp.baseEnv n hNotInDelta

/-- Constructive negative refutation of delta shadowing: a malicious delta redefining `"Nat"`
    from `baseEnv` fails `deltaNoShadow` fail-closed. -/
theorem refutation_delta_shadowing_rejected :
    let natDecl : CicDecl :=
      { name := "Nat"
        levelParams := []
        typeExpr := .sort (.succ .zero)
        kind := .indDecl 0 0 ["Nat"] ["Nat.zero", "Nat.succ"] true 0
        digest := 42 }
    let maliciousDelta : CicDecl :=
      { name := "Nat"
        levelParams := []
        typeExpr := .sort .zero
        kind := .axiomDecl
        digest := 99 }
    deltaNoShadow [natDecl] [maliciousDelta] = false := by
  decide

-- ============================================================================
-- 6. Fuel-Bounded Bidirectional Checker & End-to-End Soundness
-- ============================================================================

/-- Explicit fail-closed result type of the fuel-bounded executable checker. -/
inductive CicCheckResult (α : Type) : Type where
  | ok : α → CicCheckResult α
  | errFuelExhausted : CicCheckResult α
  | errTypeMismatch : CicCheckResult α
  | errForbiddenAxiom : CicCheckResult α
  | errInvalidDecl : CicCheckResult α
  deriving DecidableEq, Repr

/-- Executable fuel-bounded syntactic/level-normalizing conversion check sound w.r.t. `CicDefEq`. -/
def checkDefEqFuel : Nat → CicExpr → CicExpr → Bool
  | 0, _, _ => false
  | fuel + 1, e₁, e₂ =>
      if e₁ == e₂ then
        true
      else
        match e₁, e₂ with
        | .sort u, .sort v => levelEq (fuel + 1) u v
        | .app f₁ a₁, .app f₂ a₂ =>
            checkDefEqFuel fuel f₁ f₂ && checkDefEqFuel fuel a₁ a₂
        | .lam ty₁ b₁, .lam ty₂ b₂ =>
            checkDefEqFuel fuel ty₁ ty₂ && checkDefEqFuel fuel b₁ b₂
        | .forallE ty₁ b₁, .forallE ty₂ b₂ =>
            checkDefEqFuel fuel ty₁ ty₂ && checkDefEqFuel fuel b₁ b₂
        | .letE ty₁ v₁ b₁, .letE ty₂ v₂ b₂ =>
            checkDefEqFuel fuel ty₁ ty₂ && checkDefEqFuel fuel v₁ v₂ && checkDefEqFuel fuel b₁ b₂
        | .proj tn₁ i₁ s₁, .proj tn₂ i₂ s₂ =>
            (tn₁ == tn₂) && (i₁ == i₂) && checkDefEqFuel fuel s₁ s₂
        | _, _ => false

theorem checkDefEqFuel_sound (env : CicEnv) :
    ∀ (fuel : Nat) (Γ : CicCtx) (e₁ e₂ : CicExpr),
      checkDefEqFuel fuel e₁ e₂ = true →
      CicDefEq env Γ e₁ e₂
  | 0, _, _, _, h => by simp [checkDefEqFuel] at h
  | fuel + 1, Γ, e₁, e₂, h => by
      unfold checkDefEqFuel at h
      by_cases hEq : (e₁ == e₂) = true
      · have hSame : e₁ = e₂ := eq_of_beq hEq
        subst hSame
        exact CicDefEq.refl Γ e₁
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
        cases e₁ <;> cases e₂ <;> simp only at h <;> try cases h
        case sort.sort u v =>
          exact CicDefEq.sortEq Γ u v (levelEq_sound (fuel + 1) u v h)
        case app.app f₁ a₁ f₂ a₂ =>
          simp only [Bool.and_eq_true] at h
          exact CicDefEq.appCong
            (checkDefEqFuel_sound env fuel Γ f₁ f₂ h.1)
            (checkDefEqFuel_sound env fuel Γ a₁ a₂ h.2)
        case lam.lam ty₁ b₁ ty₂ b₂ =>
          simp only [Bool.and_eq_true] at h
          exact CicDefEq.lamCong
            (checkDefEqFuel_sound env fuel Γ ty₁ ty₂ h.1)
            (checkDefEqFuel_sound env fuel (ty₁ :: Γ) b₁ b₂ h.2)
        case forallE.forallE ty₁ b₁ ty₂ b₂ =>
          simp only [Bool.and_eq_true] at h
          exact CicDefEq.forallCong
            (checkDefEqFuel_sound env fuel Γ ty₁ ty₂ h.1)
            (checkDefEqFuel_sound env fuel (ty₁ :: Γ) b₁ b₂ h.2)
        case letE.letE ty₁ v₁ b₁ ty₂ v₂ b₂ =>
          simp only [Bool.and_eq_true] at h
          exact CicDefEq.letCong
            (checkDefEqFuel_sound env fuel Γ ty₁ ty₂ h.1.1)
            (checkDefEqFuel_sound env fuel Γ v₁ v₂ h.1.2)
            (checkDefEqFuel_sound env fuel (ty₁ :: Γ) b₁ b₂ h.2)
        case proj.proj tn₁ i₁ s₁ tn₂ i₂ s₂ =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨htn, hi⟩, hs⟩
          subst htn; subst hi
          exact CicDefEq.projCong (checkDefEqFuel_sound env fuel Γ s₁ s₂ hs)

/-- Executable fuel-bounded bidirectional type inference kernel (`fuel = 0` fails closed). -/
def inferTypeFuel : Nat → CicEnv → CicCtx → CicExpr → CicCheckResult CicExpr
  | 0, _, _, _ => .errFuelExhausted
  | fuel + 1, env, Γ, e =>
      match e with
      | .bvar i =>
          match ctxLookup Γ i with
          | some ty => .ok ty
          | none => .errTypeMismatch
      | .sort u => .ok (.sort (.succ u))
      | .const n us =>
          match envLookup env n with
          | some d =>
              if us.length == d.levelParams.length then
                .ok (instExprLevels d.levelParams us d.typeExpr)
              else
                .errTypeMismatch
          | none => .errTypeMismatch
      | .app f a =>
          match inferTypeFuel fuel env Γ f with
          | .ok (.forallE dom cod) =>
              match inferTypeFuel fuel env Γ a with
              | .ok aTy =>
                  match inferTypeFuel fuel env Γ dom with
                  | .ok (.sort _) =>
                      if checkDefEqFuel (fuel + 1) aTy dom then
                        .ok (instExpr a cod)
                      else
                        .errTypeMismatch
                  | .ok _ => .errTypeMismatch
                  | .errFuelExhausted => .errFuelExhausted
                  | .errTypeMismatch => .errTypeMismatch
                  | .errForbiddenAxiom => .errForbiddenAxiom
                  | .errInvalidDecl => .errInvalidDecl
              | .errFuelExhausted => .errFuelExhausted
              | .errTypeMismatch => .errTypeMismatch
              | .errForbiddenAxiom => .errForbiddenAxiom
              | .errInvalidDecl => .errInvalidDecl
          | .ok _ => .errTypeMismatch
          | .errFuelExhausted => .errFuelExhausted
          | .errTypeMismatch => .errTypeMismatch
          | .errForbiddenAxiom => .errForbiddenAxiom
          | .errInvalidDecl => .errInvalidDecl
      | .lam dom body =>
          match inferTypeFuel fuel env Γ dom with
          | .ok (.sort _) =>
              match inferTypeFuel fuel env (dom :: Γ) body with
              | .ok cod => .ok (.forallE dom cod)
              | err => err
          | .ok _ => .errTypeMismatch
          | err => err
      | .forallE dom cod =>
          match inferTypeFuel fuel env Γ dom with
          | .ok (.sort u) =>
              match inferTypeFuel fuel env (dom :: Γ) cod with
              | .ok (.sort v) => .ok (.sort (.imax u v))
              | .ok _ => .errTypeMismatch
              | err => err
          | .ok _ => .errTypeMismatch
          | err => err
      | .letE ty val body =>
          match inferTypeFuel fuel env Γ ty with
          | .ok (.sort _) =>
              match inferTypeFuel fuel env Γ val with
              | .ok valTy =>
                  if checkDefEqFuel (fuel + 1) valTy ty then
                    match inferTypeFuel fuel env (ty :: Γ) body with
                    | .ok bodyTy => .ok (instExpr val bodyTy)
                    | err => err
                  else
                    .errTypeMismatch
              | err => err
          | .ok _ => .errTypeMismatch
          | err => err
      | .lit (.natVal _) =>
          if envHasName env "Nat" then .ok (.const "Nat" []) else .errTypeMismatch
      | .lit (.strVal _) =>
          if envHasName env "String" then .ok (.const "String" []) else .errTypeMismatch
      | .proj _ _ _ => .errTypeMismatch

private theorem envLookup_name_eq (env : CicEnv) (n : String) (d : CicDecl)
    (h : envLookup env n = some d) : d.name = n := by
  induction env with
  | nil => cases h
  | cons x xs ih =>
      simp only [envLookup] at h
      split at h
      · next hx =>
          cases h
          exact eq_of_beq hx
      · exact ih h

theorem inferTypeFuel_sound :
    ∀ (fuel : Nat) (env : CicEnv) (Γ : CicCtx) (e T : CicExpr),
      inferTypeFuel fuel env Γ e = .ok T →
      CicHasType env Γ e T
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, env, Γ, e, T, h => by
      cases e with
      | bvar i =>
          unfold inferTypeFuel at h; dsimp only at h
          cases hLook : ctxLookup Γ i with
          | none => simp only [hLook] at h; cases h
          | some ty =>
              simp only [hLook, CicCheckResult.ok.injEq] at h
              subst h
              exact CicHasType.bvar Γ i ty hLook
      | sort u =>
          unfold inferTypeFuel at h; cases h
          exact CicHasType.sort Γ u
      | const n us =>
          unfold inferTypeFuel at h; dsimp only at h
          cases hLook : envLookup env n with
          | none => simp only [hLook] at h; cases h
          | some d =>
              simp only [hLook] at h
              split at h
              · next hLen =>
                  cases h
                  have hName : d.name = n := envLookup_name_eq env n d hLook
                  have hLook' : envLookup env d.name = some d := by rw [hName]; exact hLook
                  rw [← hName]
                  exact CicHasType.const Γ d us hLook' (eq_of_beq hLen)
              · cases h
      | app f a =>
          unfold inferTypeFuel at h; dsimp only at h
          cases hf : inferTypeFuel fuel env Γ f <;> simp only [hf] at h <;> try cases h
          next fTy =>
          cases fTy <;> simp only at h <;> try cases h
          next dom cod =>
          cases ha : inferTypeFuel fuel env Γ a <;> simp only [ha] at h <;> try cases h
          next aTy =>
          cases hdom : inferTypeFuel fuel env Γ dom <;> simp only [hdom] at h <;> try cases h
          next domTy =>
          cases domTy <;> simp only at h <;> try cases h
          next u =>
          split at h
          · next hEq =>
              cases h
              have hfT := inferTypeFuel_sound fuel env Γ f (.forallE dom cod) hf
              have haT := inferTypeFuel_sound fuel env Γ a aTy ha
              have hdomT := inferTypeFuel_sound fuel env Γ dom (.sort u) hdom
              have hConv := checkDefEqFuel_sound env (fuel + 1) Γ aTy dom hEq
              exact CicHasType.app hfT (CicHasType.conv haT hdomT hConv)
          · cases h
      | lam dom body =>
          unfold inferTypeFuel at h; dsimp only at h
          cases hdom : inferTypeFuel fuel env Γ dom <;> simp only [hdom] at h <;> try cases h
          next domTy =>
          cases domTy <;> simp only at h <;> try cases h
          next u =>
          cases hbody : inferTypeFuel fuel env (dom :: Γ) body <;> simp only [hbody] at h <;> try cases h
          next cod =>
          exact CicHasType.lam
            (inferTypeFuel_sound fuel env Γ dom (.sort u) hdom)
            (inferTypeFuel_sound fuel env (dom :: Γ) body cod hbody)
      | forallE dom cod =>
          unfold inferTypeFuel at h; dsimp only at h
          cases hdom : inferTypeFuel fuel env Γ dom <;> simp only [hdom] at h <;> try cases h
          next domTy =>
          cases domTy <;> simp only at h <;> try cases h
          next u =>
          cases hcod : inferTypeFuel fuel env (dom :: Γ) cod <;> simp only [hcod] at h <;> try cases h
          next codTy =>
          cases codTy <;> simp only at h <;> try cases h
          next v =>
          exact CicHasType.forallE
            (inferTypeFuel_sound fuel env Γ dom (.sort u) hdom)
            (inferTypeFuel_sound fuel env (dom :: Γ) cod (.sort v) hcod)
      | letE ty val body =>
          unfold inferTypeFuel at h; dsimp only at h
          cases hty : inferTypeFuel fuel env Γ ty <;> simp only [hty] at h <;> try cases h
          next tySort =>
          cases tySort <;> simp only at h <;> try cases h
          next u =>
          cases hval : inferTypeFuel fuel env Γ val <;> simp only [hval] at h <;> try cases h
          next valTy =>
          split at h
          · next hEq =>
              cases hbody : inferTypeFuel fuel env (ty :: Γ) body <;> simp only [hbody] at h <;> try cases h
              next bodyTy =>
              have htyT := inferTypeFuel_sound fuel env Γ ty (.sort u) hty
              have hvalT := inferTypeFuel_sound fuel env Γ val valTy hval
              have hConv := checkDefEqFuel_sound env (fuel + 1) Γ valTy ty hEq
              have hbodyT := inferTypeFuel_sound fuel env (ty :: Γ) body bodyTy hbody
              exact CicHasType.letE htyT (CicHasType.conv hvalT htyT hConv) hbodyT
          · cases h
      | lit l =>
          cases l with
          | natVal n =>
              unfold inferTypeFuel at h; dsimp only at h
              split at h
              · next hNat =>
                  cases h
                  exact CicHasType.natLit Γ n hNat
              · cases h
          | strVal s =>
              unfold inferTypeFuel at h; dsimp only at h
              split at h
              · next hStr =>
                  cases h
                  exact CicHasType.strLit Γ s hStr
              · cases h
      | proj _ _ _ =>
          unfold inferTypeFuel at h; cases h

/-- Fuel-bounded single-declaration checker (`fuel = 0` fails closed). -/
def checkDeclFuel : Nat → CicEnv → CicDecl → CicCheckResult Unit
  | 0, _, _ => .errFuelExhausted
  | fuel + 1, prevEnv, d =>
      if envHasName prevEnv d.name then
        .errInvalidDecl
      else if !declPermittedAxiom d then
        .errForbiddenAxiom
      else
        match d.kind with
        | .axiomDecl =>
            match inferTypeFuel fuel prevEnv [] d.typeExpr with
            | .ok (.sort _) => .ok ()
            | .ok _ => .errTypeMismatch
            | .errFuelExhausted => .errFuelExhausted
            | _ => .errTypeMismatch
        | .defDecl val | .opaqueDecl val =>
            match inferTypeFuel fuel prevEnv [] d.typeExpr with
            | .ok (.sort _) =>
                match inferTypeFuel fuel prevEnv [] val with
                | .ok valTy =>
                    if checkDefEqFuel (fuel + 1) valTy d.typeExpr then
                      .ok ()
                    else
                      .errTypeMismatch
                | .errFuelExhausted => .errFuelExhausted
                | _ => .errTypeMismatch
            | .ok _ => .errTypeMismatch
            | .errFuelExhausted => .errFuelExhausted
            | _ => .errTypeMismatch
        | .thmDecl val =>
            match inferTypeFuel fuel prevEnv [] d.typeExpr with
            | .ok (.sort u) =>
                if isStrictPropLevel (fuel + 1) u then
                  match inferTypeFuel fuel prevEnv [] val with
                  | .ok valTy =>
                      if checkDefEqFuel (fuel + 1) valTy d.typeExpr then
                        .ok ()
                      else
                        .errTypeMismatch
                  | .errFuelExhausted => .errFuelExhausted
                  | _ => .errTypeMismatch
                else
                  .errTypeMismatch
            | .ok _ => .errTypeMismatch
            | .errFuelExhausted => .errFuelExhausted
            | _ => .errTypeMismatch
        | .quotDecl _ =>
            if !quotEqSingleCtorValid prevEnv then
              .errInvalidDecl
            else
              match inferTypeFuel fuel prevEnv [] d.typeExpr with
              | .ok (.sort _) => .ok ()
              | .ok _ => .errTypeMismatch
              | .errFuelExhausted => .errFuelExhausted
              | _ => .errTypeMismatch
        | .indDecl _ _ _ _ _ _ =>
            if !indBlockMutualSccValid d then
              .errInvalidDecl
            else
              match inferTypeFuel fuel prevEnv [] d.typeExpr with
              | .ok (.sort _) => .ok ()
              | .ok _ => .errTypeMismatch
              | .errFuelExhausted => .errFuelExhausted
              | _ => .errTypeMismatch
        | .ctorDecl induct _ _ _ =>
            if !envHasName prevEnv induct then
              .errInvalidDecl
            else
              match inferTypeFuel fuel prevEnv [] d.typeExpr with
              | .ok (.sort _) => .ok ()
              | .ok _ => .errTypeMismatch
              | .errFuelExhausted => .errFuelExhausted
              | _ => .errTypeMismatch
        | .recDecl _ _ _ _ _ _ _ =>
            match inferTypeFuel fuel prevEnv [] d.typeExpr with
            | .ok (.sort _) => .ok ()
            | .ok _ => .errTypeMismatch
            | .errFuelExhausted => .errFuelExhausted
            | _ => .errTypeMismatch

theorem checkDeclFuel_sound :
    ∀ (fuel : Nat) (prevEnv : CicEnv) (d : CicDecl),
      checkDeclFuel fuel prevEnv d = .ok () →
      CicDeclWf prevEnv d
  | 0, _, _, h => by cases h
  | f + 1, prevEnv, d, h => by
      simp only [checkDeclFuel] at h
      cases hDup : envHasName prevEnv d.name with
      | true => simp only [hDup, ↓reduceIte] at h; cases h
      | false =>
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at h
          cases hAx : declPermittedAxiom d with
          | false => simp only [hAx, Bool.not_false, ↓reduceIte] at h; cases h
          | true =>
              simp only [hAx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              refine ⟨hDup, hAx, ?_⟩
              cases hKind : d.kind with
              | axiomDecl =>
                  simp only [hKind] at h
                  cases ht : inferTypeFuel f prevEnv [] d.typeExpr <;> simp only [ht] at h <;> try cases h
                  next ty =>
                  cases ty <;> simp only at h <;> try cases h
                  next u => exact ⟨u, inferTypeFuel_sound f prevEnv [] d.typeExpr (.sort u) ht⟩
              | defDecl val =>
                  simp only [hKind] at h
                  cases ht : inferTypeFuel f prevEnv [] d.typeExpr <;> simp only [ht] at h <;> try cases h
                  next ty =>
                  cases ty <;> simp only at h <;> try cases h
                  next u =>
                  cases hv : inferTypeFuel f prevEnv [] val <;> simp only [hv] at h <;> try cases h
                  next valTy =>
                  split at h <;> try cases h
                  next hConv =>
                  have hTyT := inferTypeFuel_sound f prevEnv [] d.typeExpr (.sort u) ht
                  have hValT := inferTypeFuel_sound f prevEnv [] val valTy hv
                  have hEq := checkDefEqFuel_sound prevEnv (f + 1) [] valTy d.typeExpr hConv
                  exact ⟨⟨u, hTyT⟩, CicHasType.conv hValT hTyT hEq⟩
              | opaqueDecl val =>
                  simp only [hKind] at h
                  cases ht : inferTypeFuel f prevEnv [] d.typeExpr <;> simp only [ht] at h <;> try cases h
                  next ty =>
                  cases ty <;> simp only at h <;> try cases h
                  next u =>
                  cases hv : inferTypeFuel f prevEnv [] val <;> simp only [hv] at h <;> try cases h
                  next valTy =>
                  split at h <;> try cases h
                  next hConv =>
                  have hTyT := inferTypeFuel_sound f prevEnv [] d.typeExpr (.sort u) ht
                  have hValT := inferTypeFuel_sound f prevEnv [] val valTy hv
                  have hEq := checkDefEqFuel_sound prevEnv (f + 1) [] valTy d.typeExpr hConv
                  exact ⟨⟨u, hTyT⟩, CicHasType.conv hValT hTyT hEq⟩
              | thmDecl val =>
                  simp only [hKind] at h
                  cases ht : inferTypeFuel f prevEnv [] d.typeExpr <;> simp only [ht] at h <;> try cases h
                  next ty =>
                  cases ty <;> simp only at h <;> try cases h
                  next u =>
                  split at h <;> try cases h
                  next hProp =>
                  cases hv : inferTypeFuel f prevEnv [] val <;> simp only [hv] at h <;> try cases h
                  next valTy =>
                  split at h <;> try cases h
                  next hConv =>
                  have hU0 : ∀ ρ, evalLevel ρ u = evalLevel ρ .zero := by
                    intro ρ
                    simpa [evalLevel] using isStrictPropLevel_sound (f + 1) u hProp ρ
                  have hTyT := inferTypeFuel_sound f prevEnv [] d.typeExpr (.sort u) ht
                  have hTyProp : CicHasType prevEnv [] d.typeExpr (.sort .zero) :=
                    CicHasType.conv hTyT (CicHasType.sort [] .zero)
                      (CicDefEq.sortEq [] u .zero hU0)
                  have hValT := inferTypeFuel_sound f prevEnv [] val valTy hv
                  have hEq := checkDefEqFuel_sound prevEnv (f + 1) [] valTy d.typeExpr hConv
                  exact ⟨hTyProp, CicHasType.conv hValT hTyProp hEq⟩
              | quotDecl qk =>
                  simp only [hKind] at h
                  cases hEqV : quotEqSingleCtorValid prevEnv with
                  | false => simp only [hEqV, Bool.not_false, ↓reduceIte] at h; cases h
                  | true =>
                      simp only [hEqV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases ht : inferTypeFuel f prevEnv [] d.typeExpr <;> simp only [ht] at h <;> try cases h
                      next ty =>
                      cases ty <;> simp only at h <;> try cases h
                      next u => exact ⟨rfl, u, inferTypeFuel_sound f prevEnv [] d.typeExpr (.sort u) ht⟩
              | indDecl np ni all ctors isRec numNested =>
                  simp only [hKind] at h
                  cases hScc : indBlockMutualSccValid d with
                  | false => simp only [hScc, Bool.not_false, ↓reduceIte] at h; cases h
                  | true =>
                      simp only [hScc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases ht : inferTypeFuel f prevEnv [] d.typeExpr <;> simp only [ht] at h <;> try cases h
                      next ty =>
                      cases ty <;> simp only at h <;> try cases h
                      next u => exact ⟨rfl, u, inferTypeFuel_sound f prevEnv [] d.typeExpr (.sort u) ht⟩
              | ctorDecl induct cidx np nf =>
                  simp only [hKind] at h
                  cases hInd : envHasName prevEnv induct with
                  | false => simp only [hInd, Bool.not_false, ↓reduceIte] at h; cases h
                  | true =>
                      simp only [hInd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases ht : inferTypeFuel f prevEnv [] d.typeExpr <;> simp only [ht] at h <;> try cases h
                      next ty =>
                      cases ty <;> simp only at h <;> try cases h
                      next u => exact ⟨hInd, u, inferTypeFuel_sound f prevEnv [] d.typeExpr (.sort u) ht⟩
              | recDecl all np ni nm nmin rules isK =>
                  simp only [hKind] at h
                  cases ht : inferTypeFuel f prevEnv [] d.typeExpr <;> simp only [ht] at h <;> try cases h
                  next ty =>
                  cases ty <;> simp only at h <;> try cases h
                  next u => exact ⟨u, inferTypeFuel_sound f prevEnv [] d.typeExpr (.sort u) ht⟩

/-- Fuel-bounded whole-environment checker (chronological tail-to-head). -/
def checkEnvFuel : Nat → CicEnv → CicCheckResult Unit
  | 0, _ => .errFuelExhausted
  | _ + 1, [] => .ok ()
  | fuel + 1, d :: prevEnv =>
      match checkEnvFuel fuel prevEnv with
      | .ok () => checkDeclFuel (fuel + 1) prevEnv d
      | err => err

theorem checkEnvFuel_sound :
    ∀ (fuel : Nat) (env : CicEnv),
      checkEnvFuel fuel env = .ok () →
      CicEnvWf env
  | 0, _, h => by cases h
  | _ + 1, [], _ => CicEnvWf.nil
  | fuel + 1, d :: prevEnv, h => by
      simp only [checkEnvFuel] at h
      cases hPrev : checkEnvFuel fuel prevEnv <;> simp only [hPrev] at h <;> try cases h
      next u =>
      cases u
      exact CicEnvWf.cons
        (checkEnvFuel_sound fuel prevEnv hPrev)
        (checkDeclFuel_sound (fuel + 1) prevEnv d h)

/-- Top-level fuel-bounded theorem checker: verifies the entire environment AND confirms
    the target root is a monomorphic theorem (`T : Sort 0`, `v : T`) inside `env`. -/
def checkTheoremFuel : Nat → CicEnv → String → CicCheckResult CicExpr
  | 0, _, _ => .errFuelExhausted
  | fuel + 1, env, targetName =>
      match checkEnvFuel (fuel + 1) env with
      | .ok () =>
          match envLookup env targetName with
          | some d =>
              match d.kind with
              | .thmDecl val =>
                  if d.levelParams.isEmpty then
                    match inferTypeFuel fuel env [] d.typeExpr with
                    | .ok (.sort u) =>
                        if isStrictPropLevel (fuel + 1) u then
                          match inferTypeFuel fuel env [] val with
                          | .ok valTy =>
                              if checkDefEqFuel (fuel + 1) valTy d.typeExpr then
                                .ok d.typeExpr
                              else
                                .errTypeMismatch
                          | .errFuelExhausted => .errFuelExhausted
                          | _ => .errTypeMismatch
                        else
                          .errTypeMismatch
                    | .ok _ => .errTypeMismatch
                    | .errFuelExhausted => .errFuelExhausted
                    | _ => .errTypeMismatch
                  else
                    .errInvalidDecl
              | _ => .errInvalidDecl
          | none => .errInvalidDecl
      | .errFuelExhausted => .errFuelExhausted
      | .errTypeMismatch => .errTypeMismatch
      | .errForbiddenAxiom => .errForbiddenAxiom
      | .errInvalidDecl => .errInvalidDecl

/-- Explicit fuel exhaustion ALWAYS fails closed (`fuel = 0` NEVER returns `.ok`). -/
theorem fuel_zero_fails_closed (env : CicEnv) (targetName : String) :
    checkTheoremFuel 0 env targetName = .errFuelExhausted ∧
    checkEnvFuel 0 env = .errFuelExhausted := by
  exact ⟨rfl, rfl⟩

/-- End-to-end soundness of the fuel-bounded CIC kernel checker (`r[NKERN-SOUND-01]`):
    whenever `checkTheoremFuel fuel env targetName = .ok ty`, then:
    1. `CicEnvWf env` (acyclic, non-shadowing, every declaration well-typed),
    2. `envAxiomsPermitted env = true` (axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`),
    3. `targetName` resolves to a monomorphic theorem `d` in `env` whose type `ty` inhabits
       strict `Prop` (`Sort 0`) and whose proof term `val` has type `ty`. -/
theorem fuel_bounded_checker_sound :
    ∀ (fuel : Nat) (env : CicEnv) (targetName : String) (ty : CicExpr),
      checkTheoremFuel fuel env targetName = .ok ty →
      CicEnvWf env ∧
      envAxiomsPermitted env = true ∧
      (∃ d val,
        envLookup env targetName = some d ∧
        d.levelParams = [] ∧
        d.typeExpr = ty ∧
        d.kind = .thmDecl val ∧
        CicHasType env [] ty (.sort .zero) ∧
        CicHasType env [] val ty)
  | 0, _, _, _, h => by cases h
  | f + 1, env, targetName, ty, h => by
      simp only [checkTheoremFuel] at h
      cases hEnv : checkEnvFuel (f + 1) env <;> simp only [hEnv] at h <;> try cases h
      next u =>
      cases u
      cases hLook : envLookup env targetName <;> simp only [hLook] at h <;> try cases h
      next d =>
      cases hKind : d.kind <;> simp only [hKind] at h <;> try cases h
      next val =>
      split at h <;> try cases h
      next hMono =>
      cases ht : inferTypeFuel f env [] d.typeExpr <;> simp only [ht] at h <;> try cases h
      next tySort =>
      cases tySort <;> simp only at h <;> try cases h
      next lvl =>
      split at h <;> try cases h
      next hProp =>
      cases hv : inferTypeFuel f env [] val <;> simp only [hv] at h <;> try cases h
      next valTy =>
      split at h <;> try cases h
      next hConv =>
      have hWf := checkEnvFuel_sound (f + 1) env hEnv
      have hAx := env_wf_implies_permitted_axioms hWf
      have hLpNil : d.levelParams = [] := List.isEmpty_iff.mp hMono
      have hU0 : ∀ ρ, evalLevel ρ lvl = evalLevel ρ .zero := by
        intro ρ
        simpa [evalLevel] using isStrictPropLevel_sound (f + 1) lvl hProp ρ
      have hTyT := inferTypeFuel_sound f env [] d.typeExpr (.sort lvl) ht
      have hTyProp : CicHasType env [] d.typeExpr (.sort .zero) :=
        CicHasType.conv hTyT (CicHasType.sort [] .zero)
          (CicDefEq.sortEq [] lvl .zero hU0)
      have hValT := inferTypeFuel_sound f env [] val valTy hv
      have hEq := checkDefEqFuel_sound env (f + 1) [] valTy d.typeExpr hConv
      exact ⟨hWf, hAx, d, val, rfl, hLpNil, rfl, hKind, hTyProp,
        CicHasType.conv hValT hTyProp hEq⟩

end Noble.LeanExportCicSpec
