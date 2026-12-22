/-!
# NobleKernelCheckRulesSound — Pure Lean 4.35 Soundness & Negative Refutations of Core CIC Kernel Rules

Formalizes the semantic soundness AND explicit negative refutations of all 6 core
Calculus of Inductive Constructions (CIC) kernel checking rules mirrored in
`crates/noble-pcc-elf-core`:

1. **K-Target Recursor Biconditional (`checkRecKFlag`):**
   Exact biconditional matching Lean 4 `is_k_target`, negative refutations for 0-ctor `Prop`
   (`MyFalse.rec`), forged `k = false` on single-ctor zero-field `Prop` (`MyTrue.rec`/`Eq.rec`),
   mutual/non-`Prop` inductives, and semantic soundness of K-reduction under proof irrelevance.
2. **Inductive `isRec` & Mutual Sibling Consistency (`checkIndIsRec`):**
   Exact biconditional enforcing sibling agreement across mutual blocks and forbidding forged
   `isRec = true` on non-recursive, non-nested inductives.
3. **`Prop → Type` Large Elimination Soundness (`checkPropLargeElim`):**
   Exact biconditional permitting large elimination out of `Prop` ONLY on single-inductive
   0-ctor (`False`/`Empty`) or 1-ctor with all-`Prop`/index-bound fields (`Eq`/`Acc`/`True`),
   paired with constructive Lean proofs deriving `False` from large elimination on a 2-ctor
   `Prop` (`PropBool`) or a data-carrying `Prop` (`PropBox`), and explicit checker rejections.
4. **Girard Impossibility & `Pi` `imax` Predicativity (`checkSortTyping`, `checkPiSort`, `imaxLevel`):**
   Universal impossibility of `Sort u : Sort u` and finite universe cycles, exact `imaxLevel`
   zero characterization (`imaxLevel u v = 0 ↔ v = 0`), predicative lower bounds for `Pi` into
   `Type`, and symbolic level valuation refutation of parametric `Sort u` spoofing `Prop`.
5. **Transitive Axiom-Type Pinning (`checkPinnedAxiom`):**
   Exact pins matching `PINNED_AXIOM_{PROPEXT,CLASSICAL_CHOICE,QUOT_SOUND}_DIGEST` in
   `crates/noble-pcc-elf-core/src/lean_kernel_ind_core.rs`, proving that even declaring
   `name = "propext"` with a forged type (`False`) is rejected alongside `sorryAx` and
   `Lean.ofReduceBool`.
6. **Strict Positivity (`checkStrictlyPositive`):**
   Recursive strict-positivity checker over mutual inductive blocks `Ind.all`, constructive
   Curry/Russell paradox proof that non-strictly-positive `Bad : (Bad → False) → Bad` derives
   `False`, universal rejection of negative, double-negative, mutual-negative, and unpinned
   nested occurrences, and positive controls for `Nat`, `List`, and higher-order `W`-types.

Standalone pure Lean 4.35: zero local imports, zero `sorry`, zero `admit`, zero `native_decide`,
zero `bv_decide`, zero `unsafe`, zero `axiom` (`#print axioms ⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace NobleKernelCheckRulesSound

-- ============================================================================
-- Section 1: K-Target Recursor Biconditional (`checkRecKFlag`)
-- ============================================================================

/-- Exact Lean 4 K-target predicate for an inductive declaration:
    `Prop`-valued (`indIsProp`), single inductive in block (`blockIndCount == 1`),
    single constructor (`ctorCount == 1`), and zero constructor fields (`singleCtorZeroFields`). -/
def isKTarget (indIsProp : Bool) (blockIndCount ctorCount : Nat)
    (singleCtorZeroFields : Bool) : Bool :=
  indIsProp && (blockIndCount == 1) && (ctorCount == 1) && singleCtorZeroFields

/-- Exact biconditional K-flag validator mirrored in `noble-pcc-elf-core`. -/
def checkRecKFlag (indIsProp : Bool) (blockIndCount ctorCount : Nat)
    (singleCtorZeroFields declaredK : Bool) : Bool :=
  declaredK == isKTarget indIsProp blockIndCount ctorCount singleCtorZeroFields

/-- Exact biconditional characterization of `checkRecKFlag`. -/
theorem checkRecKFlag_iff (indIsProp : Bool) (blockIndCount ctorCount : Nat)
    (singleCtorZeroFields declaredK : Bool) :
    checkRecKFlag indIsProp blockIndCount ctorCount singleCtorZeroFields declaredK = true ↔
      declaredK = (indIsProp && (blockIndCount == 1) && (ctorCount == 1) && singleCtorZeroFields) := by
  simp [checkRecKFlag, isKTarget]

/-- Negative control: `MyFalse.rec` (0-constructor `Prop`) MUST reject `declaredK = true`. -/
theorem neg_k_true_on_zero_ctor_prop_rejected (singleCtorZeroFields : Bool) :
    checkRecKFlag true 1 0 singleCtorZeroFields true = false := by
  simp [checkRecKFlag, isKTarget]

/-- Negative control: `MyTrue.rec` / `Eq.rec` (1-constructor, 0-field `Prop`) MUST reject
    forging `declaredK = false`. -/
theorem neg_k_false_on_single_ctor_zero_field_prop_rejected :
    checkRecKFlag true 1 1 true false = false := by
  decide

/-- Negative control: any non-`Prop` inductive (`indIsProp = false`) OR any mutual block
    (`blockIndCount ≠ 1`) MUST reject `declaredK = true`. -/
theorem neg_k_true_on_mutual_or_type_rejected
    (indIsProp : Bool) (blockIndCount ctorCount : Nat) (singleCtorZeroFields : Bool)
    (hBad : indIsProp = false ∨ blockIndCount ≠ 1) :
    checkRecKFlag indIsProp blockIndCount ctorCount singleCtorZeroFields true = false := by
  rcases hBad with hProp | hBlock
  · subst hProp
    simp [checkRecKFlag, isKTarget]
  · have hBeq : (blockIndCount == 1) = false := beq_false_of_ne hBlock
    simp [checkRecKFlag, isKTarget, hBeq]

/-- Negative control: a 2-or-more-constructor `Prop` (e.g. `Or`, `PropBool`) rejects `declaredK = true`. -/
theorem neg_k_true_on_two_ctor_prop_rejected (ctorCount : Nat) (hGe : ctorCount ≥ 2)
    (singleCtorZeroFields : Bool) :
    checkRecKFlag true 1 ctorCount singleCtorZeroFields true = false := by
  have hNe : ctorCount ≠ 1 := by omega
  have hBeq : (ctorCount == 1) = false := beq_false_of_ne hNe
  simp [checkRecKFlag, isKTarget, hBeq]

/-- Negative control: a single-constructor `Prop` with `≥ 1` field rejects `declaredK = true`. -/
theorem neg_k_true_on_nonempty_fields_prop_rejected :
    checkRecKFlag true 1 1 false true = false := by
  decide

/-- Positive controls: `Eq.rec`/`True.rec` (`k = true`), `Nat.rec` (`k = false`), `False.rec` (`k = false`). -/
theorem pos_k_true_on_eq_accepted :
    checkRecKFlag true 1 1 true true = true := by
  decide

theorem pos_k_false_on_nat_accepted :
    checkRecKFlag false 1 2 false false = true := by
  decide

theorem pos_k_false_on_false_accepted :
    checkRecKFlag true 1 0 false false = true := by
  decide

/-- Semantic soundness of K-reduction under proof irrelevance (non-dependent motive):
    whenever `checkRecKFlag ... true = true`, the target is guaranteed to be a single non-mutual
    1-constructor 0-field `Prop`, and for ANY target proposition `P : Prop`, canonical zero-field
    constructor `c : P`, major premise `h : P`, motive `A : Sort u`, and recursor `elim : P → A`
    satisfying the ι-rule `elim c = minor`, proof irrelevance forces `h = c` and `elim h = minor`.
    Thus replacing `elim h` with `minor` (K-reduction) preserves exact semantic denotation. -/
theorem k_reduction_sound_under_proof_irrel
    {indIsProp : Bool} {blockIndCount ctorCount : Nat} {singleCtorZeroFields : Bool}
    (hK : checkRecKFlag indIsProp blockIndCount ctorCount singleCtorZeroFields true = true)
    (P : Prop) (c h : P) {A : Sort u} (minor : A)
    (elim : P → A) (hIota : elim c = minor) :
    (indIsProp = true ∧ blockIndCount = 1 ∧ ctorCount = 1 ∧ singleCtorZeroFields = true) ∧
      (h = c ∧ elim h = minor) := by
  rw [checkRecKFlag_iff] at hK
  have hTarget :
      indIsProp = true ∧ blockIndCount = 1 ∧ ctorCount = 1 ∧ singleCtorZeroFields = true := by
    cases indIsProp <;> cases singleCtorZeroFields <;> simp at hK
    exact ⟨rfl, hK.1, hK.2, rfl⟩
  have hIrrel : h = c := rfl
  have hSem : elim h = minor := by
    rw [hIrrel]
    exact hIota
  exact ⟨hTarget, hIrrel, hSem⟩

/-- Dependent-motive semantic soundness of K-reduction under proof irrelevance:
    for ANY dependent motive `C : P → Sort u`, `minor : C c`, and dependent recursor
    `elim : (h : P) → C h` with `elim c = minor`, every major premise `h : P` satisfies
    `HEq (elim h) minor` (and `C h = C c`). -/
theorem k_reduction_dependent_sound_under_proof_irrel
    {indIsProp : Bool} {blockIndCount ctorCount : Nat} {singleCtorZeroFields : Bool}
    (hK : checkRecKFlag indIsProp blockIndCount ctorCount singleCtorZeroFields true = true)
    (P : Prop) (c h : P) {C : P → Sort u} (minor : C c)
    (elim : (x : P) → C x) (hIota : elim c = minor) :
    (indIsProp = true ∧ blockIndCount = 1 ∧ ctorCount = 1 ∧ singleCtorZeroFields = true) ∧
      (C h = C c ∧ HEq (elim h) minor) := by
  rw [checkRecKFlag_iff] at hK
  have hTarget :
      indIsProp = true ∧ blockIndCount = 1 ∧ ctorCount = 1 ∧ singleCtorZeroFields = true := by
    cases indIsProp <;> cases singleCtorZeroFields <;> simp at hK
    exact ⟨rfl, hK.1, hK.2, rfl⟩
  have hIrrel : h = c := rfl
  have hTy : C h = C c := congrArg C hIrrel
  have hHeq : HEq (elim h) minor := by
    cases hIrrel
    exact heq_of_eq hIota
  exact ⟨hTarget, hTy, hHeq⟩

-- ============================================================================
-- Section 2: Inductive `isRec` & Mutual Sibling Consistency (`checkIndIsRec`)
-- ============================================================================

/-- Exact inductive `isRec` and mutual-sibling consistency validator mirrored in `noble-pcc-elf-core`:
    all siblings in the mutual block MUST agree (`siblingsMatch = true`), and declaring
    `declaredIsRec = true` requires a genuine structural witness (`isNested ∨ hasRecField`). -/
def checkIndIsRec (declaredIsRec siblingsMatch isNested hasRecField : Bool) : Bool :=
  siblingsMatch && (!declaredIsRec || isNested || hasRecField)

/-- Exact biconditional characterization of `checkIndIsRec`. -/
theorem checkIndIsRec_iff (declaredIsRec siblingsMatch isNested hasRecField : Bool) :
    checkIndIsRec declaredIsRec siblingsMatch isNested hasRecField = true ↔
      siblingsMatch = true ∧ (declaredIsRec = true → isNested = true ∨ hasRecField = true) := by
  cases declaredIsRec <;> cases siblingsMatch <;> cases isNested <;> cases hasRecField <;>
    simp [checkIndIsRec]

/-- Negative control: forging `isRec = true` on a non-nested, non-recursive inductive is
    universally rejected regardless of `siblingsMatch`. -/
theorem neg_forged_isRec_on_nonrecursive_rejected (siblingsMatch : Bool) :
    checkIndIsRec true siblingsMatch false false = false := by
  cases siblingsMatch <;> rfl

/-- Negative control: any mutual-block sibling disagreement (`siblingsMatch = false`) is
    universally rejected regardless of `declaredIsRec`, `isNested`, or `hasRecField`. -/
theorem neg_sibling_isRec_mismatch_rejected (declaredIsRec isNested hasRecField : Bool) :
    checkIndIsRec declaredIsRec false isNested hasRecField = false := by
  rfl

/-- Structural soundness: whenever `checkIndIsRec` admits `declaredIsRec = true`, there exists a
    concrete structural witness (`isNested = true ∨ hasRecField = true`) and full sibling agreement. -/
theorem checkIndIsRec_forbids_unwitnessed_rec
    (siblingsMatch isNested hasRecField : Bool)
    (hOk : checkIndIsRec true siblingsMatch isNested hasRecField = true) :
    siblingsMatch = true ∧ (isNested = true ∨ hasRecField = true) := by
  rw [checkIndIsRec_iff] at hOk
  exact ⟨hOk.1, hOk.2 rfl⟩

/-- Positive controls for `checkIndIsRec`. -/
theorem pos_ind_isRec_nonrecursive_accepted :
    checkIndIsRec false true false false = true := by
  decide

theorem pos_ind_isRec_recursive_field_accepted :
    checkIndIsRec true true false true = true := by
  decide

theorem pos_ind_isRec_nested_accepted :
    checkIndIsRec true true true false = true := by
  decide

-- ============================================================================
-- Section 3: `Prop → Type` Large Elimination Soundness (`checkPropLargeElim`)
-- ============================================================================

/-- Exact `Prop → Type` large-elimination eligibility check mirrored in `noble-pcc-elf-core`.
    Large elimination out of a `Prop` inductive is permitted iff:
    - it is a single (non-mutual) inductive (`blockIndCount == 1`), AND
    - either it has `0` constructors (`False` / empty `Prop`), OR
    - it has `1` constructor whose fields are all `Prop`-typed or bound as indices
      (`allFieldsPropOrIndex = true`, covering `True`, `Eq`, `Acc`, `And`). -/
def checkPropLargeElim (blockIndCount ctorCount : Nat) (allFieldsPropOrIndex : Bool) : Bool :=
  (blockIndCount == 1) && ((ctorCount == 0) || ((ctorCount == 1) && allFieldsPropOrIndex))

/-- Exact biconditional characterization of `checkPropLargeElim`. -/
theorem checkPropLargeElim_iff (blockIndCount ctorCount : Nat) (allFieldsPropOrIndex : Bool) :
    checkPropLargeElim blockIndCount ctorCount allFieldsPropOrIndex = true ↔
      blockIndCount = 1 ∧ (ctorCount = 0 ∨ (ctorCount = 1 ∧ allFieldsPropOrIndex = true)) := by
  simp [checkPropLargeElim]

/-- A 2-constructor proposition mirroring `Bool` placed in `Prop`. -/
inductive PropBool : Prop where
  | ptrue : PropBool
  | pfalse : PropBool

/-- Constructive refutation: if the 2-constructor `Prop` inductive `PropBool` admitted large
    elimination into `Bool : Type` separating `ptrue ↦ true` and `pfalse ↦ false`, then `False`
    is immediately derivable from proof irrelevance (`PropBool.ptrue = PropBool.pfalse`). -/
theorem large_elim_of_two_ctor_prop_inconsistent :
    ¬ ∃ (elim : PropBool → Bool), elim PropBool.ptrue = true ∧ elim PropBool.pfalse = false := by
  rintro ⟨elim, hTrue, hFalse⟩
  have hIrrel : PropBool.ptrue = PropBool.pfalse := rfl
  have hEq : true = false := hTrue.symm.trans ((congrArg elim hIrrel).trans hFalse)
  exact Bool.noConfusion hEq

/-- A 1-constructor proposition carrying a non-`Prop` data field (`Bool : Type`). -/
inductive PropBox : Prop where
  | mk : Bool → PropBox

/-- Constructive refutation: if a 1-constructor `Prop` inductive carrying a non-`Prop`,
    non-index-bound data field (`PropBox`) admitted large elimination `proj : PropBox → Bool`
    satisfying `proj (mk b) = b`, then `False` is immediately derivable from proof irrelevance. -/
theorem large_elim_of_data_field_prop_inconsistent :
    ¬ ∃ (proj : PropBox → Bool), ∀ b : Bool, proj (PropBox.mk b) = b := by
  rintro ⟨proj, hProj⟩
  have hIrrel : PropBox.mk true = PropBox.mk false := rfl
  have hEq : true = false := (hProj true).symm.trans ((congrArg proj hIrrel).trans (hProj false))
  exact Bool.noConfusion hEq

/-- Negative control: `checkPropLargeElim` rejects `PropBool` (and any `Prop` with `≥ 2` ctors). -/
theorem neg_prop_bool_large_elim_rejected (ctorCount : Nat) (hGe : ctorCount ≥ 2)
    (allFieldsPropOrIndex : Bool) :
    checkPropLargeElim 1 ctorCount allFieldsPropOrIndex = false := by
  have hNe0 : ctorCount ≠ 0 := by omega
  have hNe1 : ctorCount ≠ 1 := by omega
  have hB0 : (ctorCount == 0) = false := beq_false_of_ne hNe0
  have hB1 : (ctorCount == 1) = false := beq_false_of_ne hNe1
  simp [checkPropLargeElim, hB0, hB1]

/-- Negative control: `checkPropLargeElim` rejects a 1-constructor `Prop` with a non-`Prop`,
    non-index-bound data field (e.g. `PropBox`, `Exists`, `Nonempty`). -/
theorem neg_prop_data_field_large_elim_rejected :
    checkPropLargeElim 1 1 false = false := by
  decide

/-- Negative control: `checkPropLargeElim` rejects mutual `Prop` inductives (`blockIndCount ≠ 1`). -/
theorem neg_mutual_prop_large_elim_rejected (blockIndCount ctorCount : Nat)
    (hNe : blockIndCount ≠ 1) (allFieldsPropOrIndex : Bool) :
    checkPropLargeElim blockIndCount ctorCount allFieldsPropOrIndex = false := by
  have hB : (blockIndCount == 1) = false := beq_false_of_ne hNe
  simp [checkPropLargeElim, hB]

/-- Positive controls: `False` (0-ctor `Prop`) and `Eq`/`True`/`Acc` (1-ctor all-`Prop`/index-bound)
    are admitted by `checkPropLargeElim`. -/
theorem pos_false_large_elim_accepted (allFieldsPropOrIndex : Bool) :
    checkPropLargeElim 1 0 allFieldsPropOrIndex = true := by
  simp [checkPropLargeElim]

theorem pos_eq_large_elim_accepted :
    checkPropLargeElim 1 1 true = true := by
  decide

/-- Semantic soundness of 0-ctor `Prop` large elimination: `False` eliminates cleanly into any
    universe `Sort u` without introducing inconsistency. -/
theorem prop_zero_ctor_large_elim_sound (α : Sort u) :
    Nonempty (False → α) :=
  ⟨fun h => False.elim h⟩

-- ============================================================================
-- Section 4: Girard Impossibility & `Pi` `imax` Predicativity
-- ============================================================================

/-- Exact `Sort` typing rule: `Sort u : Sort v` holds iff `v = u + 1`. -/
def checkSortTyping (u v : Nat) : Bool :=
  v == u + 1

/-- Exact Lean 4 `imax` universe level function: `0` when `v = 0` (impredicative `Prop`),
    otherwise `max u v` (predicative `Type` hierarchy). -/
def imaxLevel (u v : Nat) : Nat :=
  if v = 0 then 0 else Nat.max u v

/-- Exact `Pi` (`ForallE`) sort typing rule:
    for `A : Sort u` and `B : Sort v`, `(x : A) → B : Sort w` holds iff `w = imaxLevel u v`. -/
def checkPiSort (u v w : Nat) : Bool :=
  w == imaxLevel u v

/-- Exact biconditional characterization of `checkSortTyping`. -/
theorem checkSortTyping_iff (u v : Nat) :
    checkSortTyping u v = true ↔ v = u + 1 := by
  simp [checkSortTyping]

/-- Girard's `Sort u : Sort u` is universally impossible for every universe level `u`. -/
theorem sort_self_typing_impossible (u : Nat) :
    checkSortTyping u u = false := by
  simp [checkSortTyping]

/-- Strict universe stratification: `Sort u : Sort v` forces `u < v`. -/
theorem checkSortTyping_strict_lt {u v : Nat} (h : checkSortTyping u v = true) :
    u < v := by
  rw [checkSortTyping_iff] at h
  omega

/-- No universe downgrade or self-typing (`v ≤ u`) is ever accepted. -/
theorem sort_downgrade_impossible (u v : Nat) (hLe : v ≤ u) :
    checkSortTyping u v = false := by
  have hNe : v ≠ u + 1 := by omega
  simp [checkSortTyping, hNe]

/-- Inductive reachability along `checkSortTyping` steps (`k ≥ 1` steps). -/
inductive SortChain : Nat → Nat → Prop where
  | step {u v : Nat} : checkSortTyping u v = true → SortChain u v
  | trans {u v w : Nat} : checkSortTyping u v = true → SortChain v w → SortChain u w

/-- Every non-empty `Sort` typing chain strictly increases universe level (`u < v`). -/
theorem sort_chain_strict_lt {u v : Nat} (h : SortChain u v) : u < v := by
  induction h with
  | step hStep => exact checkSortTyping_strict_lt hStep
  | trans hStep _ ih =>
      have hLt := checkSortTyping_strict_lt hStep
      omega

/-- No finite Girard/Hurkens universe typing cycle of ANY length `≥ 1` can exist. -/
theorem sort_typing_chain_acyclic (u : Nat) : ¬ SortChain u u := by
  intro hCycle
  have hLt : u < u := sort_chain_strict_lt hCycle
  omega

/-- Exact zero characterization of `imaxLevel`: `imaxLevel u v = 0 ↔ v = 0`. -/
theorem pi_imax_zero_iff (u v : Nat) :
    imaxLevel u v = 0 ↔ v = 0 := by
  unfold imaxLevel
  split
  · next hv0 => simp [hv0]
  · next hvn0 =>
      constructor
      · intro hMax
        have hGe : v ≤ Nat.max u v := Nat.le_max_right u v
        omega
      · intro hv0
        exact absurd hv0 hvn0

/-- A `Pi` type whose codomain lives in `Type` (`v > 0`) NEVER collapses into `Prop` (`Sort 0`). -/
theorem pi_sort_into_type_never_prop (u v : Nat) (hv : v > 0) :
    imaxLevel u v > 0 := by
  have hNe : imaxLevel u v ≠ 0 := by
    intro h0
    have hv0 : v = 0 := (pi_imax_zero_iff u v).mp h0
    omega
  omega

/-- Predicativity bounds: whenever codomain `v > 0`, `imaxLevel u v` dominates BOTH `u` and `v`. -/
theorem pi_imax_predicative_bounds (u v : Nat) (hv : v > 0) :
    u ≤ imaxLevel u v ∧ v ≤ imaxLevel u v := by
  have hNe : v ≠ 0 := by omega
  simp [imaxLevel, hNe, Nat.le_max_left, Nat.le_max_right]

/-- Exact biconditional characterization of `checkPiSort`. -/
theorem checkPiSort_iff (u v w : Nat) :
    checkPiSort u v w = true ↔ w = imaxLevel u v := by
  simp [checkPiSort]

/-- Negative control: forging `(x : Sort u) → Sort v : Prop` when `v > 0` is universally rejected. -/
theorem neg_pi_into_type_forged_prop_rejected (u v : Nat) (hv : v > 0) :
    checkPiSort u v 0 = false := by
  have hPos : imaxLevel u v > 0 := pi_sort_into_type_never_prop u v hv
  have hNe : (0 : Nat) ≠ imaxLevel u v := by omega
  simp [checkPiSort, hNe]

/-- Positive control: impredicative quantification into `Prop` (`v = 0`) lands in `Prop` (`0`). -/
theorem pos_pi_into_prop_impredicative_accepted (u : Nat) :
    checkPiSort u 0 0 = true := by
  simp [checkPiSort, imaxLevel]

/-- Symbolic universe level AST (mirroring `LevelNode` in `lean_kernel_level_core.rs`). -/
inductive SymLevel : Type where
  | zero : SymLevel
  | succ : SymLevel → SymLevel
  | max : SymLevel → SymLevel → SymLevel
  | imax : SymLevel → SymLevel → SymLevel
  | param : Nat → SymLevel
  deriving DecidableEq, Repr

/-- Valuation semantics of symbolic universe levels. -/
def evalSymLevel (ρ : Nat → Nat) : SymLevel → Nat
  | .zero => 0
  | .succ a => evalSymLevel ρ a + 1
  | .max a b => Nat.max (evalSymLevel ρ a) (evalSymLevel ρ b)
  | .imax a b => imaxLevel (evalSymLevel ρ a) (evalSymLevel ρ b)
  | .param p => ρ p

/-- Symbolic Girard impossibility: under EVERY valuation `ρ`, `eval(l) ≠ eval(succ l)`. -/
theorem sym_sort_self_typing_impossible (ρ : Nat → Nat) (l : SymLevel) :
    evalSymLevel ρ l ≠ evalSymLevel ρ (.succ l) := by
  simp [evalSymLevel]

/-- Symbolic `imax` zero characterization under any valuation `ρ`. -/
theorem sym_imax_zero_iff (ρ : Nat → Nat) (a b : SymLevel) :
    evalSymLevel ρ (.imax a b) = 0 ↔ evalSymLevel ρ b = 0 := by
  simp [evalSymLevel, pi_imax_zero_iff]

/-- Negative control: a polymorphic universe parameter `Param p` is NOT universally `Prop`
    (refuting `Sort u` spoofing `Prop` proof irrelevance). -/
theorem neg_param_level_not_universally_prop (p : Nat) :
    ¬ (∀ ρ : Nat → Nat, evalSymLevel ρ (.param p) = 0) := by
  intro hAll
  have h1 := hAll (fun _ => 1)
  simp [evalSymLevel] at h1

-- ============================================================================
-- Section 5: Transitive Axiom-Type Pinning (`checkPinnedAxiom`)
-- ============================================================================

/-- Compiled-in Lean 4.35 transitive Merkle digest for `propext`
    (exact 256-bit match for `PINNED_AXIOM_PROPEXT_DIGEST` in `lean_kernel_ind_core.rs`). -/
def pinnedPropextDigest : Nat :=
  0x058ed42bc1c2439945697caed0a1d80585771f64ffaf84e93b7e971ff334f97a

/-- Compiled-in Lean 4.35 transitive Merkle digest for `Classical.choice`
    (exact 256-bit match for `PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST` in `lean_kernel_ind_core.rs`). -/
def pinnedClassicalChoiceDigest : Nat :=
  0x33f85606a192824cba6fbde975f0d53a9f4641e51331fe90d80fb2fd37b65b52

/-- Compiled-in Lean 4.35 transitive Merkle digest for `Quot.sound`
    (exact 256-bit match for `PINNED_AXIOM_QUOT_SOUND_DIGEST` in `lean_kernel_ind_core.rs`). -/
def pinnedQuotSoundDigest : Nat :=
  0xa61d69833baf16308cb4655d5ee1ab263ffe73bd63f850f5f329e7b940ddd651

/-- Concrete representative forged digest for `axiom propext : False`. -/
def forgedFalseTypeDigest : Nat :=
  0xdeadbeef0000000000000000000000000000000000000000000000000000fa15

/-- Exact transitive axiom-type pinning guard mirrored in `noble-pcc-elf-core`:
    admits ONLY `(name, typeDigest)` pairs whose name is in
    `{"propext", "Classical.choice", "Quot.sound"}` AND whose transitive Merkle type digest
    matches the exact compiled-in Lean 4.35 pin. -/
def checkPinnedAxiom (name : String) (typeDigest : Nat) : Bool :=
  if name == "propext" then
    typeDigest == pinnedPropextDigest
  else if name == "Classical.choice" then
    typeDigest == pinnedClassicalChoiceDigest
  else if name == "Quot.sound" then
    typeDigest == pinnedQuotSoundDigest
  else
    false

/-- Exact biconditional characterization of `checkPinnedAxiom`. -/
theorem checkPinnedAxiom_iff (name : String) (typeDigest : Nat) :
    checkPinnedAxiom name typeDigest = true ↔
      (name = "propext" ∧ typeDigest = pinnedPropextDigest) ∨
      (name = "Classical.choice" ∧ typeDigest = pinnedClassicalChoiceDigest) ∨
      (name = "Quot.sound" ∧ typeDigest = pinnedQuotSoundDigest) := by
  unfold checkPinnedAxiom
  by_cases h1 : name = "propext"
  · subst h1
    simp
  · by_cases h2 : name = "Classical.choice"
    · subst h2
      simp
    · by_cases h3 : name = "Quot.sound"
      · subst h3
        simp
      · have hb1 : (name == "propext") = false := beq_false_of_ne h1
        have hb2 : (name == "Classical.choice") = false := beq_false_of_ne h2
        have hb3 : (name == "Quot.sound") = false := beq_false_of_ne h3
        simp [hb1, hb2, hb3, h1, h2, h3]

/-- Abstract axiom type classification modeling canonical Lean 4.35 axiom types vs forged `False`. -/
inductive AxiomTypeClass : Type where
  | propextType : AxiomTypeClass
  | classicalChoiceType : AxiomTypeClass
  | quotSoundType : AxiomTypeClass
  | falseType : AxiomTypeClass
  | otherType : AxiomTypeClass
  deriving DecidableEq, Repr

/-- Soundness against `False`-backdoor spoofing:
    under ANY collision-resistant transitive digest function `digest : AxiomTypeClass → Nat`
    binding the 3 canonical Lean 4.35 axiom types to their compiled-in pins, NO axiom declaration
    (even one forged with `name = "propext"`, `"Classical.choice"`, or `"Quot.sound"`) can ever
    pass `checkPinnedAxiom` with type `False` (`AxiomTypeClass.falseType`). -/
theorem pinnedAxiom_sound_no_false_backdoor
    (digest : AxiomTypeClass → Nat)
    (hInj : ∀ t₁ t₂, digest t₁ = digest t₂ → t₁ = t₂)
    (hPropext : digest .propextType = pinnedPropextDigest)
    (hChoice : digest .classicalChoiceType = pinnedClassicalChoiceDigest)
    (hQuot : digest .quotSoundType = pinnedQuotSoundDigest)
    (name : String) :
    checkPinnedAxiom name (digest .falseType) = false := by
  cases h : checkPinnedAxiom name (digest .falseType)
  · rfl
  · rw [checkPinnedAxiom_iff] at h
    rcases h with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩
    · have hEq := hInj .falseType .propextType (hd.trans hPropext.symm)
      exact AxiomTypeClass.noConfusion hEq
    · have hEq := hInj .falseType .classicalChoiceType (hd.trans hChoice.symm)
      exact AxiomTypeClass.noConfusion hEq
    · have hEq := hInj .falseType .quotSoundType (hd.trans hQuot.symm)
      exact AxiomTypeClass.noConfusion hEq

/-- Negative control: declaring `name = "propext"` with ANY forged digest `typeDigest ≠ pinnedPropextDigest`
    (in particular `axiom propext : False`) is universally rejected. -/
theorem neg_forged_propext_false_rejected (typeDigest : Nat)
    (hForged : typeDigest ≠ pinnedPropextDigest) :
    checkPinnedAxiom "propext" typeDigest = false := by
  have hBeq : (typeDigest == pinnedPropextDigest) = false := beq_false_of_ne hForged
  simp [checkPinnedAxiom, hBeq]

/-- Concrete witness: `checkPinnedAxiom "propext" forgedFalseTypeDigest = false`. -/
theorem neg_forged_propext_false_witness_rejected :
    checkPinnedAxiom "propext" forgedFalseTypeDigest = false := by
  decide

/-- Negative control: `sorryAx` is universally rejected for EVERY possible digest (even if an
    adversary replays a legitimate pinned digest). -/
theorem neg_sorryAx_rejected (typeDigest : Nat) :
    checkPinnedAxiom "sorryAx" typeDigest = false := by
  simp [checkPinnedAxiom]

/-- Negative control: native-reduction axiom `Lean.ofReduceBool` is universally rejected. -/
theorem neg_native_decide_axiom_rejected (typeDigest : Nat) :
    checkPinnedAxiom "Lean.ofReduceBool" typeDigest = false := by
  simp [checkPinnedAxiom]

/-- Closed-world theorem: any admitted axiom MUST have one of the 3 permitted names. -/
theorem pinnedAxiom_closed_world_only_three_names (name : String) (typeDigest : Nat)
    (hOk : checkPinnedAxiom name typeDigest = true) :
    name = "propext" ∨ name = "Classical.choice" ∨ name = "Quot.sound" := by
  rw [checkPinnedAxiom_iff] at hOk
  rcases hOk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Positive controls for the 3 pinned canonical Lean 4.35 axioms. -/
theorem pos_propext_pinned_accepted :
    checkPinnedAxiom "propext" pinnedPropextDigest = true := by
  decide

theorem pos_classical_choice_pinned_accepted :
    checkPinnedAxiom "Classical.choice" pinnedClassicalChoiceDigest = true := by
  decide

theorem pos_quot_sound_pinned_accepted :
    checkPinnedAxiom "Quot.sound" pinnedQuotSoundDigest = true := by
  decide

-- ============================================================================
-- Section 6: Strict Positivity (`checkStrictlyPositive`)
-- ============================================================================

/-- Minimal CIC type AST for strict-positivity verification over a mutual inductive block `Ind.all`. -/
inductive PosTypeExpr : Type where
  /-- Constant/type/parameter identifier (e.g. `False`, `Nat`, `List`, `Bad`, `α`). -/
  | const : Nat → PosTypeExpr
  /-- Application `f a` (e.g. `List α`). -/
  | app : PosTypeExpr → PosTypeExpr → PosTypeExpr
  /-- Function arrow `dom → cod`. -/
  | arrow : PosTypeExpr → PosTypeExpr → PosTypeExpr
  deriving DecidableEq, Repr

/-- Returns `true` iff any inductive name in `indIds` (`Ind.all`) occurs syntactically in `e`. -/
def mentionsAny (indIds : List Nat) : PosTypeExpr → Bool
  | .const n => indIds.contains n
  | .app f a => mentionsAny indIds f || mentionsAny indIds a
  | .arrow dom cod => mentionsAny indIds dom || mentionsAny indIds cod

/-- Splits an application spine `(((h a₁) a₂) ... aₙ)` into `(h, [a₁, ..., aₙ])`. -/
def splitAppSpine : PosTypeExpr → PosTypeExpr × List PosTypeExpr
  | .app f a =>
      let (h, args) := splitAppSpine f
      (h, args ++ [a])
  | e => (e, [])

/-- Exact recursive strict-positivity check on a single constructor field type over `Ind.all`
    (mirroring `check_strictly_positive_step` in `lean_kernel_ind_core.rs`):
    - If no inductive in `indIds` is mentioned (`NoIndMention`), trivially strictly positive.
    - If `dom → cod` (`ForallArrow`), `dom` MUST NOT mention `indIds` AND `cod` MUST be strictly positive.
    - Otherwise (`AppliedHead`), the application spine head MUST be `.const n` with `n ∈ indIds`
      and NO argument in the spine may mention `indIds` (forbidding unpinned nested inductives
      and recursive index occurrences). -/
def checkStrictlyPositiveField (indIds : List Nat) : PosTypeExpr → Bool
  | .const n =>
      if !mentionsAny indIds (.const n) then true else indIds.contains n
  | .arrow dom cod =>
      if !mentionsAny indIds (.arrow dom cod) then
        true
      else
        !mentionsAny indIds dom && checkStrictlyPositiveField indIds cod
  | .app f a =>
      if !mentionsAny indIds (.app f a) then
        true
      else
        let (head, args) := splitAppSpine (.app f a)
        match head with
        | .const n => indIds.contains n && args.all (fun arg => !mentionsAny indIds arg)
        | _ => false

/-- Strict-positivity check across all field types of all constructors of an inductive block. -/
def checkStrictlyPositive (indIds : List Nat) (ctorFieldLists : List (List PosTypeExpr)) : Bool :=
  ctorFieldLists.all (fun fields => fields.all (checkStrictlyPositiveField indIds))

/-- Structural lemma: any arrow field whose domain mentions an inductive in `indIds` is
    UNIVERSALLY rejected by `checkStrictlyPositiveField`. -/
theorem checkStrictlyPositiveField_arrow_neg_rejected
    (indIds : List Nat) (dom cod : PosTypeExpr)
    (hDomMentions : mentionsAny indIds dom = true) :
    checkStrictlyPositiveField indIds (.arrow dom cod) = false := by
  simp [checkStrictlyPositiveField, mentionsAny, hDomMentions]

/-- Constructive Russell/Curry paradox demonstrating WHY strict positivity is mandatory:
    if a non-strictly-positive inductive `Bad : Type | mk : (Bad → False) → Bad` were admitted
    with its constructor `mk : (Bad → False) → Bad` and destructor/recursor `unmk : Bad → (Bad → False)`,
    then `False` is immediately derivable with ZERO axioms. -/
theorem non_strictly_positive_bad_derives_false
    (Bad : Type)
    (mk : (Bad → False) → Bad)
    (unmk : Bad → (Bad → False)) :
    False := by
  let omega : Bad → False := fun x => unmk x x
  exact omega (mk omega)

/-- Negative refutation: `Bad : Type | mk : (Bad → False) → Bad` (negative occurrence on the
    LHS of an arrow) is UNIVERSALLY rejected by `checkStrictlyPositive` for ANY distinct or
    arbitrary identifier IDs `badId`, `falseId`. -/
theorem neg_negative_occurrence_bad_ind_rejected (badId falseId : Nat) :
    checkStrictlyPositive [badId] [[.arrow (.const badId) (.const falseId)]] = false := by
  have hDom : mentionsAny [badId] (.const badId) = true := by
    simp [mentionsAny]
  have hField :
      checkStrictlyPositiveField [badId] (.arrow (.const badId) (.const falseId)) = false :=
    checkStrictlyPositiveField_arrow_neg_rejected [badId] (.const badId) (.const falseId) hDom
  simp [checkStrictlyPositive, hField]

/-- Negative refutation: double-negative (positive, but NOT strictly positive)
    `Bad2 : Type | mk : ((Bad2 → False) → False) → Bad2` is universally rejected. -/
theorem neg_double_negative_occurrence_rejected (badId falseId : Nat) :
    checkStrictlyPositive [badId]
      [[.arrow (.arrow (.const badId) (.const falseId)) (.const falseId)]] = false := by
  have hDom : mentionsAny [badId] (.arrow (.const badId) (.const falseId)) = true := by
    simp [mentionsAny]
  have hField :=
    checkStrictlyPositiveField_arrow_neg_rejected
      [badId] (.arrow (.const badId) (.const falseId)) (.const falseId) hDom
  simp [checkStrictlyPositive, hField]

/-- Negative refutation: mutual-block negative occurrence (`A` and `B` in `Ind.all = [aId, bId]`,
    where `A`'s constructor takes `B → False`) is universally rejected. -/
theorem neg_mutual_negative_occurrence_rejected (aId bId falseId : Nat) :
    checkStrictlyPositive [aId, bId] [[.arrow (.const bId) (.const falseId)]] = false := by
  have hDom : mentionsAny [aId, bId] (.const bId) = true := by
    simp [mentionsAny]
  have hField :=
    checkStrictlyPositiveField_arrow_neg_rejected
      [aId, bId] (.const bId) (.const falseId) hDom
  simp [checkStrictlyPositive, hField]

/-- Negative refutation: unpinned nested occurrence `List Bad → Bad` (where `listId ≠ badId`)
    is rejected by strict positivity. -/
theorem neg_unpinned_nested_occurrence_rejected (listId badId : Nat) (hNe : listId ≠ badId) :
    checkStrictlyPositive [badId] [[.app (.const listId) (.const badId)]] = false := by
  simp [checkStrictlyPositive, checkStrictlyPositiveField, mentionsAny, splitAppSpine, hNe]

/-- Positive control: `Nat` (`zero : Nat`, `succ : Nat → Nat`) and `List α`
    (`nil : List α`, `cons : α → List α → List α` with `alphaId ≠ listId`) BOTH pass
    `checkStrictlyPositive`. -/
theorem positive_nat_and_list_accepted (natId listId alphaId : Nat) (hNe : alphaId ≠ listId) :
    checkStrictlyPositive [natId] [[], [.const natId]] = true ∧
      checkStrictlyPositive [listId] [[], [.const alphaId, .app (.const listId) (.const alphaId)]] = true := by
  constructor
  · simp [checkStrictlyPositive, checkStrictlyPositiveField, mentionsAny]
  · simp [checkStrictlyPositive, checkStrictlyPositiveField, mentionsAny, splitAppSpine, hNe]

/-- Positive control: higher-order strictly positive W-type / Brouwer ordinal
    `Ord : Type | zero : Ord | lim : (Nat → Ord) → Ord` (where `natId ≠ ordId`) passes
    `checkStrictlyPositive`. -/
theorem pos_higher_order_wtype_accepted (ordId natId : Nat) (hNe : natId ≠ ordId) :
    checkStrictlyPositive [ordId] [[], [.arrow (.const natId) (.const ordId)]] = true := by
  simp [checkStrictlyPositive, checkStrictlyPositiveField, mentionsAny, hNe]

-- ============================================================================
-- Section 7: Master Summary Theorem Covering All 6 CIC Kernel Rules
-- ============================================================================

/-- Master soundness summary combining the core guarantees of all 6 CIC kernel checking rules
    mirrored in `noble-pcc-elf-core`:
    1. K-target biconditional rejects `MyFalse.rec` (`k = true`) and forged `MyTrue.rec` (`k = false`),
    2. `isRec` rejects forged recursion on non-recursive inductives and mutual sibling mismatches,
    3. `Prop → Type` large elimination rejects 2-ctor `PropBool` (which would derive `False`) and
       data-field `PropBox`,
    4. Girard `Sort u : Sort u` is universally impossible and `Pi` into `Type` never collapses to `Prop`,
    5. Transitive axiom pinning rejects `sorryAx` and forged `axiom propext : False`,
    6. Strict positivity rejects `Bad : (Bad → False) → Bad` while admitting `Nat` and `List`. -/
theorem all_six_kernel_check_rules_sound
    (u v : Nat) (hv : v > 0)
    (badId falseId natId listId alphaId : Nat) (hAlphaNe : alphaId ≠ listId) :
    (checkRecKFlag true 1 0 false true = false ∧ checkRecKFlag true 1 1 true false = false) ∧
    (checkIndIsRec true true false false = false ∧ checkIndIsRec false false false false = false) ∧
    (checkPropLargeElim 1 2 true = false ∧ checkPropLargeElim 1 1 false = false) ∧
    (checkSortTyping u u = false ∧ imaxLevel u v > 0) ∧
    (checkPinnedAxiom "propext" forgedFalseTypeDigest = false ∧
      checkPinnedAxiom "sorryAx" pinnedPropextDigest = false) ∧
    (checkStrictlyPositive [badId] [[.arrow (.const badId) (.const falseId)]] = false ∧
      checkStrictlyPositive [natId] [[], [.const natId]] = true ∧
      checkStrictlyPositive [listId] [[], [.const alphaId, .app (.const listId) (.const alphaId)]] = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨neg_k_true_on_zero_ctor_prop_rejected false, neg_k_false_on_single_ctor_zero_field_prop_rejected⟩
  · exact ⟨neg_forged_isRec_on_nonrecursive_rejected true, neg_sibling_isRec_mismatch_rejected false false false⟩
  · exact ⟨neg_prop_bool_large_elim_rejected 2 (by omega) true, neg_prop_data_field_large_elim_rejected⟩
  · exact ⟨sort_self_typing_impossible u, pi_sort_into_type_never_prop u v hv⟩
  · exact ⟨neg_forged_propext_false_witness_rejected, neg_sorryAx_rejected pinnedPropextDigest⟩
  · have hPos := positive_nat_and_list_accepted natId listId alphaId hAlphaNe
    exact ⟨neg_negative_occurrence_bad_ind_rejected badId falseId, hPos.1, hPos.2⟩

end NobleKernelCheckRulesSound
