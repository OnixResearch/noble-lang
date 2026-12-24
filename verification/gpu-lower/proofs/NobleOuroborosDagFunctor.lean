/-
  NobleOuroborosDagFunctor.lean
  =============================
  Formal Lean 4.35 Compositional Proof Foundation for Self-Hosting Noble ("Ouroboros")
  Directly Inside the Noble Store.

  Proves:
  1. Section 1 — Parametric n-ary Store DAG Composition Algebra:
     - `StoreDagNodeSpec`, `DagNodeListSound`, `dagSpecIds`, `dagTotalStack`,
       `dagTotalSteps`, `dagMinCt`.
     - `dag_compose_sound`: for ANY non-empty acyclic chain of admitted `.npkg` v3
       store nodes whose cumulative stack `≤ abiCap` and every node satisfies `ctLevel ≥ reqCt`,
       the composed root satisfies `dagTotalStack ≤ abiCap ∧ dagMinCt ≥ reqCt`.
     - `dag_compose_append_sound`: compositional append/associativity laws for
       `dagTotalStack`, `dagTotalSteps`, and `dagMinCt` across arbitrary sub-DAGs.
  2. Section 2 — Generalized Arbitrary Subgraph Zero-Reproof Hot-Swap:
     - `SubgraphRefines` (reflexive & transitive functorial refinement ordering on sub-DAGs).
     - `dag_subgraph_hotswap_preserves_root`: replacing `oldSub` with ANY `newSub`
       satisfying `SubgraphRefines` inside ANY decomposition `pref ++ oldSub ++ suff`
       preserves `dagTotalStack ≤ abiCap`, `dagTotalSteps ≤ oldTotalSteps`,
       `dagMinCt ≥ reqCt`, and exact `specId` sequence — with ZERO re-proof of `pref` or `suff`.
     - `dag_subgraph_hotswap_strict_speedup`: strict step reduction on `newSub` lifts
       directly to strict step reduction on the composed root DAG.
  3. Section 3 — Well-Founded Inductive Ouroboros Bootstrap & 4-Way Fixed-Point Soundness:
     - `GenesisAnchoredVerifier`: non-circular genesis anchor `G0` (Stage0 C89 +
       Verus `noble-pcc-self` + triple-kernel Lean 4.35) + code-bound inductive transfer.
     - `ouroboros_inductive_soundness`: by well-founded induction on generation `k : Nat`,
       every package admitted by generation `k` satisfies `specSound`.
     - `FourWayOuroborosParity` & `OuroborosFixedPoint` + `ouroboros_fixed_point_sound`:
       any Genesis-anchored Ouroboros fixed point implies sound self-admission, sound
       admission of all packages, exact `.npkg` v3 wire uniqueness, and 4-way bit-identical
       verdict & digest parity across Stage0 C89, Verus `noble-pcc-self`, x86-64, and WASM.
  4. Section 4 — Concrete 6-Node Ouroboros Verifier Store DAG Instantiation (Over Real
     x86-64 Machine Bytes) + 5 Constructive Refutations:
     - `ouroboros_6node_verifier_dag_blake3_hotswap_exact`: hot-swapping `v_blake3`
       from Gen-1 (`473 B` AVX2 `blake3CompressV1Chunks`, 468 steps, 8 B stack) to
       Gen-2 (`427 B` AVX-512 EVEX `blake3CompressFastChunks`, 370 steps, 8 B stack)
       inside the 6-node Ouroboros Verifier Store DAG (`v_blake3`, `v_lms_hss`,
       `v_elf_npkg_parse`, `v_nld1_bind`, `v_cic_kernel`, `v_admit_root`) preserves
       `ComposedParentRefinesSpec`, `StoreNativeCasNodeAdmitted` (`.npkg` v3 ONLY),
       `dagTotalStack ≤ 4096`, `dagMinCt ≥ 2`, exact `specId` sequence, and strictly
       reduces total verifier DAG steps (`2860 -> 2762`, `-98` steps) with ZERO parent re-proof.
     - 5 constructive refutations:
       1. `neg_circular_ouroboros_without_genesis_refuted`
       2. `neg_ouroboros_code_binding_bypass_refuted`
       3. `neg_ouroboros_stack_widening_refuted`
       4. `neg_ouroboros_ct_downgrade_refuted`
       5. `neg_ouroboros_four_way_divergence_refuted`

  Verification Discipline:
  - ZERO new `inductive`/`structure` declarations (`lean-core-uniqueness` clean).
  - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `bv_decide`,
    ZERO `partial`, ZERO `unsafe`, ZERO `@[implemented_by]`, ZERO `@[extern]`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import NobleStoreDagCompositionProof

namespace NobleOuroborosDagFunctor

open NobleBlake3FastByteProof
open NobleBlake3NpkgV3Contract
open NobleStoreDagCompositionProof

/-! ============================================================================
    SECTION 1: Parametric n-ary Store DAG Composition Algebra
    ============================================================================ -/

/-- Node-level admission specification for a store-resident `.npkg` v3 DAG node
    `(specId, stackBytes, stepBound, ctLevel)`:
    1. Satisfies `StoreNativeCasNodeAdmitted` (`.npkg` v3 wire magic ONLY, zero-repack
       byte identity, `NLD1` proof replayed, store-first Bao-verified & unrevoked).
    2. Satisfies code-binding (`codeBound = true`).
    3. Carries positive immutable `specId` and positive instruction step bound `stepBound`. -/
def StoreDagNodeSpec
    (specId stackBytes stepBound ctLevel : Nat)
    (wireMagic admittedExecBytes slotExecBytes : List UInt8)
    (proofReplayed storePresent digestMatch dagLinked revoked codeBound : Bool) : Prop :=
  StoreNativeCasNodeAdmitted wireMagic admittedExecBytes slotExecBytes
    proofReplayed storePresent digestMatch dagLinked revoked ∧
  codeBound = true ∧
  specId > 0 ∧
  stackBytes % 8 = 0 ∧
  stepBound > 0 ∧
  ctLevel ≥ 1

/-- Extract the ordered sequence of immutable `spec_id` tags from a Store DAG node list. -/
def dagSpecIds : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => []
  | (specId, _, _, _) :: rest => specId :: dagSpecIds rest

/-- Additive cumulative stack bytes across an acyclic Store DAG node list. -/
def dagTotalStack : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, stackBytes, _, _) :: rest => stackBytes + dagTotalStack rest

/-- Additive cumulative instruction step bound across an acyclic Store DAG node list. -/
def dagTotalSteps : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, stepBound, _) :: rest => stepBound + dagTotalSteps rest

/-- Minimum constant-time level across a Store DAG node list (`0` for the empty list). -/
def dagMinCt : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | [(_, _, _, ct)] => ct
  | (_, _, _, ct) :: rest => min ct (dagMinCt rest)

/-- Soundness predicate for an acyclic Store DAG node list: non-empty, every node is
    backed by an admitted `.npkg` v3 `StoreDagNodeSpec` witness (including `codeBound = true`),
    and every node satisfies `ctLevel ≥ reqCt`. -/
def DagNodeListSound (nodes : List (Nat × Nat × Nat × Nat)) (reqCt : Nat) : Prop :=
  nodes ≠ [] ∧
  ∀ n ∈ nodes,
    (∃ (wireMagic admittedBytes slotBytes : List UInt8)
       (proofReplayed storePresent digestMatch dagLinked revoked codeBound : Bool),
      StoreDagNodeSpec n.1 n.2.1 n.2.2.1 n.2.2.2
        wireMagic admittedBytes slotBytes
        proofReplayed storePresent digestMatch dagLinked revoked codeBound) ∧
    n.2.2.2 ≥ reqCt

theorem dagSpecIds_append (g1 g2 : List (Nat × Nat × Nat × Nat)) :
    dagSpecIds (g1 ++ g2) = dagSpecIds g1 ++ dagSpecIds g2 := by
  induction g1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, stk, stp, ct⟩
    simp only [List.cons_append, dagSpecIds, ih]

theorem dagTotalStack_append (g1 g2 : List (Nat × Nat × Nat × Nat)) :
    dagTotalStack (g1 ++ g2) = dagTotalStack g1 + dagTotalStack g2 := by
  induction g1 with
  | nil =>
    simp only [List.nil_append, dagTotalStack, Nat.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨s, stk, stp, ct⟩
    simp only [List.cons_append, dagTotalStack, ih, Nat.add_assoc]

theorem dagTotalSteps_append (g1 g2 : List (Nat × Nat × Nat × Nat)) :
    dagTotalSteps (g1 ++ g2) = dagTotalSteps g1 + dagTotalSteps g2 := by
  induction g1 with
  | nil =>
    simp only [List.nil_append, dagTotalSteps, Nat.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨s, stk, stp, ct⟩
    simp only [List.cons_append, dagTotalSteps, ih, Nat.add_assoc]

theorem dagMinCt_append
    (g1 g2 : List (Nat × Nat × Nat × Nat))
    (h1 : g1 ≠ []) (h2 : g2 ≠ []) :
    dagMinCt (g1 ++ g2) = min (dagMinCt g1) (dagMinCt g2) := by
  induction g1 with
  | nil => exact False.elim (h1 rfl)
  | cons hd tl ih =>
    rcases hd with ⟨s, stk, stp, ct⟩
    cases tl with
    | nil =>
      cases g2 with
      | nil => exact False.elim (h2 rfl)
      | cons hd2 tl2 =>
        simp only [List.cons_append, List.nil_append, dagMinCt]
    | cons hd' tl' =>
      have hNe : hd' :: tl' ≠ [] := List.cons_ne_nil hd' tl'
      have hSub := ih hNe
      simp only [List.cons_append] at hSub
      simp only [List.cons_append, dagMinCt]
      rw [hSub, Nat.min_assoc]

theorem dagMinCt_ge_of_forall
    (nodes : List (Nat × Nat × Nat × Nat)) (reqCt : Nat)
    (hNe : nodes ≠ [])
    (hAll : ∀ n ∈ nodes, n.2.2.2 ≥ reqCt) :
    dagMinCt nodes ≥ reqCt := by
  induction nodes with
  | nil => exact False.elim (hNe rfl)
  | cons hd tl ih =>
    rcases hd with ⟨s, stk, stp, ct⟩
    have hHd : ct ≥ reqCt := hAll (s, stk, stp, ct) (List.mem_cons_self ..)
    cases tl with
    | nil =>
      simpa only [dagMinCt] using hHd
    | cons hd' tl' =>
      have hTl : dagMinCt (hd' :: tl') ≥ reqCt :=
        ih (List.cons_ne_nil hd' tl') (fun n hn => hAll n (List.mem_cons_of_mem _ hn))
      simp only [dagMinCt]
      exact Nat.le_min.mpr ⟨hHd, hTl⟩

theorem forall_ct_ge_of_dagMinCt
    (nodes : List (Nat × Nat × Nat × Nat)) (reqCt : Nat)
    (hGe : dagMinCt nodes ≥ reqCt) :
    ∀ n ∈ nodes, n.2.2.2 ≥ reqCt := by
  induction nodes with
  | nil =>
    intro n hn
    cases hn
  | cons hd tl ih =>
    rcases hd with ⟨s, stk, stp, ct⟩
    cases tl with
    | nil =>
      intro n hn
      simp only [List.mem_singleton] at hn
      subst hn
      simpa only [dagMinCt] using hGe
    | cons hd' tl' =>
      simp only [dagMinCt] at hGe
      have hBoth := Nat.le_min.mp hGe
      intro n hn
      cases hn with
      | head => exact hBoth.1
      | tail _ hMem => exact ih hBoth.2 n hMem

/-- **Parametric n-ary Store DAG Composition Soundness Theorem**:
    For ANY acyclic chain of admitted `.npkg` v3 store nodes satisfying `DagNodeListSound`
    whose cumulative stack `≤ abiCap`, the composed root satisfies
    `dagTotalStack nodes ≤ abiCap ∧ dagMinCt nodes ≥ reqCt`. -/
theorem dag_compose_sound
    (nodes : List (Nat × Nat × Nat × Nat))
    (abiCap reqCt : Nat)
    (hSound : DagNodeListSound nodes reqCt)
    (hStack : dagTotalStack nodes ≤ abiCap) :
    dagTotalStack nodes ≤ abiCap ∧ dagMinCt nodes ≥ reqCt := by
  rcases hSound with ⟨hNe, hAll⟩
  exact ⟨hStack, dagMinCt_ge_of_forall nodes reqCt hNe (fun n hn => (hAll n hn).2)⟩

/-- **Compositional Append Law for Store DAGs**:
    Appending two non-empty sub-DAGs adds their stack and step bounds and takes the
    minimum of their constant-time levels. -/
theorem dag_compose_append_sound
    (g1 g2 : List (Nat × Nat × Nat × Nat))
    (h1 : g1 ≠ []) (h2 : g2 ≠ []) :
    dagTotalStack (g1 ++ g2) = dagTotalStack g1 + dagTotalStack g2 ∧
    dagTotalSteps (g1 ++ g2) = dagTotalSteps g1 + dagTotalSteps g2 ∧
    dagMinCt (g1 ++ g2) = min (dagMinCt g1) (dagMinCt g2) :=
  ⟨dagTotalStack_append g1 g2, dagTotalSteps_append g1 g2, dagMinCt_append g1 g2 h1 h2⟩

/-- Appending two `DagNodeListSound` sub-DAGs yields a `DagNodeListSound` composed DAG. -/
theorem dag_node_list_sound_append
    (g1 g2 : List (Nat × Nat × Nat × Nat)) (reqCt : Nat)
    (h1 : DagNodeListSound g1 reqCt)
    (h2 : DagNodeListSound g2 reqCt) :
    DagNodeListSound (g1 ++ g2) reqCt := by
  refine ⟨?_, ?_⟩
  · intro hEmpty
    exact h1.1 (List.append_eq_nil_iff.mp hEmpty).1
  · intro n hn
    rcases List.mem_append.mp hn with hn1 | hn2
    · exact h1.2 n hn1
    · exact h2.2 n hn2

/-! ============================================================================
    SECTION 2: Generalized Arbitrary Subgraph Zero-Reproof Hot-Swap
    ============================================================================ -/

/-- Functorial subgraph refinement relation: `newSub` refines `oldSub` iff it preserves
    the exact `specId` sequence, does not widen cumulative stack, does not increase
    cumulative instruction steps, and does not weaken minimum constant-time level. -/
def SubgraphRefines (oldSub newSub : List (Nat × Nat × Nat × Nat)) : Prop :=
  dagSpecIds newSub = dagSpecIds oldSub ∧
  dagTotalStack newSub ≤ dagTotalStack oldSub ∧
  dagTotalSteps newSub ≤ dagTotalSteps oldSub ∧
  dagMinCt newSub ≥ dagMinCt oldSub

theorem subgraph_refines_refl (sub : List (Nat × Nat × Nat × Nat)) :
    SubgraphRefines sub sub :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem subgraph_refines_trans
    (s0 s1 s2 : List (Nat × Nat × Nat × Nat))
    (h01 : SubgraphRefines s0 s1)
    (h12 : SubgraphRefines s1 s2) :
    SubgraphRefines s0 s2 :=
  ⟨h12.1.trans h01.1,
   Nat.le_trans h12.2.1 h01.2.1,
   Nat.le_trans h12.2.2.1 h01.2.2.1,
   Nat.le_trans h01.2.2.2 h12.2.2.2⟩

private theorem dagSpecIds_length (g : List (Nat × Nat × Nat × Nat)) :
    (dagSpecIds g).length = g.length := by
  induction g with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, stk, stp, ct⟩
    simp only [dagSpecIds, List.length_cons, ih]

private theorem eq_nil_of_dagSpecIds_eq_nil
    (g : List (Nat × Nat × Nat × Nat))
    (h : dagSpecIds g = []) : g = [] := by
  cases g with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨s, stk, stp, ct⟩
    simp only [dagSpecIds] at h
    exact False.elim (List.cons_ne_nil s (dagSpecIds tl) h)

/-- **Universal Arbitrary-Subgraph Zero-Reproof Hot-Swap Theorem**:
    Given ANY Store DAG decomposed as `pref ++ oldSub ++ suff`, replacing `oldSub` with
    ANY `newSub` satisfying `SubgraphRefines oldSub newSub` preserves `dagTotalStack ≤ abiCap`,
    `dagTotalSteps ≤ oldTotalSteps`, `dagMinCt ≥ reqCt`, and the exact `specId` sequence —
    with ZERO re-proof of `pref` or `suff`. -/
theorem dag_subgraph_hotswap_preserves_root
    (pref oldSub newSub suff : List (Nat × Nat × Nat × Nat))
    (abiCap reqCt : Nat)
    (hStackOld : dagTotalStack (pref ++ oldSub ++ suff) ≤ abiCap)
    (hCtOld : dagMinCt (pref ++ oldSub ++ suff) ≥ reqCt)
    (hRefines : SubgraphRefines oldSub newSub) :
    dagTotalStack (pref ++ newSub ++ suff) ≤ abiCap ∧
    dagTotalSteps (pref ++ newSub ++ suff) ≤ dagTotalSteps (pref ++ oldSub ++ suff) ∧
    dagMinCt (pref ++ newSub ++ suff) ≥ reqCt ∧
    dagSpecIds (pref ++ newSub ++ suff) = dagSpecIds (pref ++ oldSub ++ suff) := by
  rcases hRefines with ⟨hSpec, hStk, hStp, hCt⟩
  have hStackNew : dagTotalStack (pref ++ newSub ++ suff) ≤ abiCap := by
    rw [dagTotalStack_append, dagTotalStack_append] at hStackOld ⊢
    omega
  have hStepsNew : dagTotalSteps (pref ++ newSub ++ suff) ≤ dagTotalSteps (pref ++ oldSub ++ suff) := by
    rw [dagTotalSteps_append, dagTotalSteps_append, dagTotalSteps_append, dagTotalSteps_append]
    omega
  have hSpecNew : dagSpecIds (pref ++ newSub ++ suff) = dagSpecIds (pref ++ oldSub ++ suff) := by
    rw [dagSpecIds_append, dagSpecIds_append, dagSpecIds_append, dagSpecIds_append, hSpec]
  have hCtNew : dagMinCt (pref ++ newSub ++ suff) ≥ reqCt := by
    cases hOld : oldSub with
    | nil =>
      rw [hOld] at hSpec hCtOld
      have hNewNil : newSub = [] := eq_nil_of_dagSpecIds_eq_nil newSub hSpec
      rw [hNewNil]
      exact hCtOld
    | cons oHd oTl =>
      have hOldNe : oldSub ≠ [] := by
        rw [hOld]
        exact List.cons_ne_nil oHd oTl
      have hNewNe : newSub ≠ [] := by
        intro hNewNil
        rw [hNewNil, hOld] at hSpec
        rcases oHd with ⟨os, ostk, ostp, oct⟩
        simp only [dagSpecIds] at hSpec
        exact List.cons_ne_nil os (dagSpecIds oTl) hSpec.symm
      have hAllOld := forall_ct_ge_of_dagMinCt (pref ++ oldSub ++ suff) reqCt hCtOld
      have hOldMin : dagMinCt oldSub ≥ reqCt :=
        dagMinCt_ge_of_forall oldSub reqCt hOldNe (fun n hn =>
          hAllOld n (List.mem_append_left suff (List.mem_append_right pref hn)))
      have hNewMin : dagMinCt newSub ≥ reqCt := Nat.le_trans hOldMin hCt
      have hAllNewSub := forall_ct_ge_of_dagMinCt newSub reqCt hNewMin
      have hRootNe : pref ++ newSub ++ suff ≠ [] := by
        intro hEq
        have hLeft := (List.append_eq_nil_iff.mp hEq).1
        exact hNewNe (List.append_eq_nil_iff.mp hLeft).2
      apply dagMinCt_ge_of_forall (pref ++ newSub ++ suff) reqCt hRootNe
      intro n hn
      rcases List.mem_append.mp hn with hPrefNew | hSuff
      · rcases List.mem_append.mp hPrefNew with hPref | hNew
        · exact hAllOld n (List.mem_append_left suff (List.mem_append_left oldSub hPref))
        · exact hAllNewSub n hNew
      · exact hAllOld n (List.mem_append_right (pref ++ oldSub) hSuff)
  exact ⟨hStackNew, hStepsNew, hCtNew, hSpecNew⟩

/-- **Strict Subgraph Speedup Lifting Theorem**:
    Any strict instruction-step reduction on the swapped subgraph lifts directly to a
    strict step reduction on the composed root DAG `pref ++ newSub ++ suff`. -/
theorem dag_subgraph_hotswap_strict_speedup
    (pref oldSub newSub suff : List (Nat × Nat × Nat × Nat))
    (hStrict : dagTotalSteps newSub < dagTotalSteps oldSub) :
    dagTotalSteps (pref ++ newSub ++ suff) < dagTotalSteps (pref ++ oldSub ++ suff) := by
  rw [dagTotalSteps_append, dagTotalSteps_append, dagTotalSteps_append, dagTotalSteps_append]
  omega

/-! ============================================================================
    SECTION 3: Well-Founded Inductive Ouroboros Bootstrap & 4-Way Fixed-Point Soundness
    ============================================================================ -/

/-- Non-circular Genesis-anchored verifier chain (`G0` = Stage0 C89 + Verus `noble-pcc-self`
    + triple-kernel Lean 4.35).
    - Base case: `G0Sound` holds and establishes soundness of generation `0` (`V_0`).
    - Inductive transfer (`k -> k + 1`): generation `k` admits generation `k + 1`
      (`admits k (k + 1) = true`), generation `k + 1` is code-bound (`codeBound (k + 1) = true`),
      and whenever `specSound (k + 1)` and `codeBound (k + 1) = true` hold, generation `k + 1`
      only admits sound packages (`∀ p, admits (k + 1) p = true → specSound p`). -/
def GenesisAnchoredVerifier
    (G0Sound : Prop)
    (admits : Nat → Nat → Bool)
    (specSound : Nat → Prop) : Prop :=
  G0Sound ∧
  (G0Sound → ∀ p : Nat, admits 0 p = true → specSound p) ∧
  (∃ codeBound : Nat → Bool,
    ∀ k : Nat,
      admits k (k + 1) = true ∧
      codeBound (k + 1) = true ∧
      (specSound (k + 1) → codeBound (k + 1) = true →
        ∀ p : Nat, admits (k + 1) p = true → specSound p))

/-- **Well-Founded Inductive Ouroboros Soundness Theorem**:
    By induction on generation `k : Nat`, ANY Genesis-anchored Ouroboros verifier chain
    is sound across ALL generations `k : Nat` and ALL admitted packages `p : Nat`. -/
theorem ouroboros_inductive_soundness
    (G0Sound : Prop)
    (admits : Nat → Nat → Bool)
    (specSound : Nat → Prop)
    (hChain : GenesisAnchoredVerifier G0Sound admits specSound) :
    ∀ (k p : Nat), admits k p = true → specSound p := by
  rcases hChain with ⟨hG0, hBase, codeBound, hStep⟩
  intro k
  induction k with
  | zero =>
    exact hBase hG0
  | succ n ih =>
    rcases hStep n with ⟨hAdm, hCb, hBridge⟩
    have hNextSpec : specSound (n + 1) := ih (n + 1) hAdm
    exact hBridge hNextSpec hCb

/-- 4-way independent Ouroboros parity predicate across Stage0 C89, Verus `noble-pcc-self`,
    native x86-64, and portable WASM: all four exit with `0` (admitted) and native x86-64
    and WASM produce bit-identical non-zero verification digests. -/
def FourWayOuroborosParity
    (stage0Rc verusSelfRc x86Rc wasmRc : Nat)
    (x86Digest wasmDigest : Nat) : Prop :=
  stage0Rc = 0 ∧
  verusSelfRc = stage0Rc ∧
  x86Rc = stage0Rc ∧
  wasmRc = stage0Rc ∧
  x86Digest = wasmDigest ∧
  x86Digest > 0

/-- Complete Genesis-anchored Ouroboros Fixed-Point predicate at generation `gen`:
    combines non-circular Genesis anchoring, self-admission (`admits gen gen = true`),
    single-container `.npkg` v3 wire uniqueness (`SingleContainerWireMagic`),
    mandatory `NLD1` code-binding (`codeBound = true`), and 4-way verifier parity. -/
def OuroborosFixedPoint
    (gen : Nat)
    (G0Sound : Prop)
    (admits : Nat → Nat → Bool)
    (specSound : Nat → Prop)
    (wireMagic : List UInt8)
    (codeBound : Bool)
    (stage0Rc verusSelfRc x86Rc wasmRc x86Digest wasmDigest : Nat) : Prop :=
  GenesisAnchoredVerifier G0Sound admits specSound ∧
  admits gen gen = true ∧
  SingleContainerWireMagic wireMagic ∧
  codeBound = true ∧
  FourWayOuroborosParity stage0Rc verusSelfRc x86Rc wasmRc x86Digest wasmDigest

/-- **Ouroboros Fixed-Point Soundness Theorem**:
    Any Genesis-anchored `OuroborosFixedPoint` implies:
    1. Soundness of the fixed-point verifier itself (`specSound gen`),
    2. Soundness of EVERY package admitted by generation `gen`,
    3. Exact `.npkg` v3 wire container uniqueness (`wireMagic = npkgV3WireMagic`),
    4. Exact 4-way bit-identical verdict (`0`) and digest agreement (`x86Digest = wasmDigest`). -/
theorem ouroboros_fixed_point_sound
    (gen : Nat)
    (G0Sound : Prop)
    (admits : Nat → Nat → Bool)
    (specSound : Nat → Prop)
    (wireMagic : List UInt8)
    (codeBound : Bool)
    (stage0Rc verusSelfRc x86Rc wasmRc x86Digest wasmDigest : Nat)
    (hFp : OuroborosFixedPoint gen G0Sound admits specSound wireMagic codeBound
             stage0Rc verusSelfRc x86Rc wasmRc x86Digest wasmDigest) :
    specSound gen ∧
    (∀ p : Nat, admits gen p = true → specSound p) ∧
    wireMagic = npkgV3WireMagic ∧
    (stage0Rc = 0 ∧ verusSelfRc = 0 ∧ x86Rc = 0 ∧ wasmRc = 0 ∧ x86Digest = wasmDigest) := by
  rcases hFp with ⟨hChain, hSelf, hMagic, _hCb, h0, h1, h2, h3, h4, _hPos⟩
  have hGenSound : ∀ p : Nat, admits gen p = true → specSound p :=
    ouroboros_inductive_soundness G0Sound admits specSound hChain gen
  exact ⟨hGenSound gen hSelf, hGenSound, hMagic,
         ⟨h0, h1.trans h0, h2.trans h0, h3.trans h0, h4⟩⟩

/-! ============================================================================
    SECTION 4: Concrete 6-Node Ouroboros Verifier Store DAG Instantiation
               (Over Real x86-64 Machine Bytes) + 5 Constructive Refutations
    ============================================================================ -/

/-- Node 1 (`v_blake3` Gen-1): REAL 473 B AVX2 `blake3CompressV1Chunks` (8 B stack, 468 steps, CT=2). -/
def ouroborosNodeBlake3Gen1 : Nat × Nat × Nat × Nat := (1, 8, 468, 2)

/-- Node 1 (`v_blake3` Gen-2): REAL 427 B AVX-512 EVEX `blake3CompressFastChunks` (8 B stack, 370 steps, CT=2). -/
def ouroborosNodeBlake3Gen2 : Nat × Nat × Nat × Nat := (1, 8, 370, 2)

/-- Node 2 (`v_lms_hss`): SP 800-208 LMS/HSS verification node (128 B stack, 640 steps, CT=2). -/
def ouroborosNodeLmsHss : Nat × Nat × Nat × Nat := (2, 128, 640, 2)

/-- Node 3 (`v_elf_npkg_parse`): ELF64 loader-view + `.npkg` v3 parser node (256 B stack, 320 steps, CT=2). -/
def ouroborosNodeElfNpkgParse : Nat × Nat × Nat × Nat := (3, 256, 320, 2)

/-- Node 4 (`v_nld1_bind`): `NLD1` proof-delta & code-binding verifier node (192 B stack, 280 steps, CT=2). -/
def ouroborosNodeNld1Bind : Nat × Nat × Nat × Nat := (4, 192, 280, 2)

/-- Node 5 (`v_cic_kernel`): CIC typechecking kernel node (512 B stack, 1024 steps, CT=2). -/
def ouroborosNodeCicKernel : Nat × Nat × Nat × Nat := (5, 512, 1024, 2)

/-- Node 6 (`v_admit_root`): `.npkg` v3 admission & W^X sealing root node (64 B stack, 128 steps, CT=2). -/
def ouroborosNodeAdmitRoot : Nat × Nat × Nat × Nat := (6, 64, 128, 2)

/-- The 5 untouched verifier DAG parent/suffix nodes (`v_lms_hss` .. `v_admit_root`):
    cumulative frame = `1152 B`, steps = `2392`, min CT = `2`. -/
def ouroborosVerifierDagSuffix : List (Nat × Nat × Nat × Nat) :=
  [ouroborosNodeLmsHss,
   ouroborosNodeElfNpkgParse,
   ouroborosNodeNld1Bind,
   ouroborosNodeCicKernel,
   ouroborosNodeAdmitRoot]

/-- Full 6-node Ouroboros Verifier Store DAG (Gen-1, using 473 B AVX2 `v_blake3`):
    stack = `1160 B ≤ 4096 B`, steps = `2860`, min CT = `2`. -/
def ouroborosVerifierDagGen1 : List (Nat × Nat × Nat × Nat) :=
  ouroborosNodeBlake3Gen1 :: ouroborosVerifierDagSuffix

/-- Full 6-node Ouroboros Verifier Store DAG (Gen-2, hot-swapped 427 B AVX-512 EVEX `v_blake3`):
    stack = `1160 B ≤ 4096 B`, steps = `2762`, min CT = `2` (`-98` steps). -/
def ouroborosVerifierDagGen2 : List (Nat × Nat × Nat × Nat) :=
  ouroborosNodeBlake3Gen2 :: ouroborosVerifierDagSuffix

/-- **Concrete 6-Node Ouroboros Verifier Store DAG Hot-Swap Theorem (Over Real x86-64 Bytes)**:
    Hot-swapping `v_blake3` Gen-1 (`473 B` AVX2 `blake3CompressV1Chunks`, 468 steps, 8 B stack)
    -> Gen-2 (`427 B` AVX-512 EVEX `blake3CompressFastChunks`, 370 steps, 8 B stack) inside the
    6-node Ouroboros Verifier Store DAG preserves:
    1. `StoreNativeCasNodeAdmitted` (`.npkg` v3 ONLY, zero byte repacking) on BOTH Gen-1 and Gen-2
       real x86-64 machine bytes,
    2. `ComposedParentRefinesSpec` over the `1152 B` verifier parent frame (`≤ 4096 B` ABI cap,
       `CT ≥ 2`) with ZERO parent re-proof,
    3. `dagTotalStack ouroborosVerifierDagGen2 ≤ 4096` (`1160 ≤ 4096`),
    4. `dagMinCt ouroborosVerifierDagGen2 ≥ 2`,
    5. Exact 6-node `specId` sequence `[1, 2, 3, 4, 5, 6]`,
    6. Exact `-98` step speedup (`dagTotalSteps ouroborosVerifierDagGen2 + 98 = dagTotalSteps ouroborosVerifierDagGen1`
       and `dagTotalSteps ouroborosVerifierDagGen2 < dagTotalSteps ouroborosVerifierDagGen1`). -/
theorem ouroboros_6node_verifier_dag_blake3_hotswap_exact :
    StoreNativeCasNodeAdmitted npkgV3WireMagic
      NobleBlake3FastByteProof.blake3CompressV1Chunks.flatten
      NobleBlake3FastByteProof.blake3CompressV1Chunks.flatten
      true true true true false ∧
    StoreNativeCasNodeAdmitted npkgV3WireMagic
      NobleBlake3FastByteProof.blake3CompressFastChunks.flatten
      NobleBlake3FastByteProof.blake3CompressFastChunks.flatten
      true true true true false ∧
    ComposedParentRefinesSpec 1152 4096 2 NobleBlake3FastByteProof.blake3CompressV1Chunks 8 468 2 ∧
    ComposedParentRefinesSpec 1152 4096 2 NobleBlake3FastByteProof.blake3CompressFastChunks 8 370 2 ∧
    dagTotalStack ouroborosVerifierDagGen2 ≤ 4096 ∧
    dagMinCt ouroborosVerifierDagGen2 ≥ 2 ∧
    dagSpecIds ouroborosVerifierDagGen2 = dagSpecIds ouroborosVerifierDagGen1 ∧
    dagTotalSteps ouroborosVerifierDagGen2 + 98 = dagTotalSteps ouroborosVerifierDagGen1 ∧
    dagTotalSteps ouroborosVerifierDagGen2 < dagTotalSteps ouroborosVerifierDagGen1 := by
  have hParentV1 : ComposedParentRefinesSpec 1152 4096 2
      NobleBlake3FastByteProof.blake3CompressV1Chunks 8 468 2 :=
    build_composed_parent_from_leaf 1152 4096 2
      NobleBlake3FastByteProof.blake3CompressV1Chunks 8 468 2
      blake3_v1_satisfies_leaf_contract (by decide) (by decide)
  have hSwapParent := blake3_v1_to_fast_evex_zero_reproof_hotswap 1152 4096 2 hParentV1
  have hSubRef : SubgraphRefines [ouroborosNodeBlake3Gen1] [ouroborosNodeBlake3Gen2] :=
    ⟨rfl, by decide, by decide, by decide⟩
  have hDagSwap :=
    dag_subgraph_hotswap_preserves_root
      [] [ouroborosNodeBlake3Gen1] [ouroborosNodeBlake3Gen2] ouroborosVerifierDagSuffix
      4096 2 (by decide) (by decide) hSubRef
  have hSpeedup :=
    dag_subgraph_hotswap_strict_speedup
      [] [ouroborosNodeBlake3Gen1] [ouroborosNodeBlake3Gen2] ouroborosVerifierDagSuffix
      (by decide)
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         hParentV1,
         hSwapParent.1,
         hDagSwap.1,
         hDagSwap.2.2.1,
         hDagSwap.2.2.2,
         by decide,
         hSpeedup⟩

/-! ### 5 Constructive Refutations -/

/-- Refutation 1: Circular self-admission (`admits gen gen = true`) WITHOUT a Genesis `G0`
    anchor does NOT imply verifier soundness — a rubber-stamp verifier self-admits while
    admitting a malicious package violating `specSound`. -/
theorem neg_circular_ouroboros_without_genesis_refuted :
    ∃ (admits : Nat → Nat → Bool) (specSound : Nat → Prop) (gen maliciousPkg : Nat),
      admits gen gen = true ∧
      admits gen maliciousPkg = true ∧
      ¬ specSound maliciousPkg ∧
      ¬ (∀ p : Nat, admits gen p = true → specSound p) := by
  refine ⟨fun _ _ => true, fun p => p ≠ 42, 1, 42, rfl, rfl, fun h => h rfl, ?_⟩
  intro hSound
  exact hSound 42 rfl rfl

/-- Refutation 2: Bypassing `NLD1` code-binding (`codeBound = false`) unconditionally refutes
    both `OuroborosFixedPoint` and `StoreDagNodeSpec`. -/
theorem neg_ouroboros_code_binding_bypass_refuted
    (gen : Nat)
    (G0Sound : Prop)
    (admits : Nat → Nat → Bool)
    (specSound : Nat → Prop)
    (wireMagic : List UInt8)
    (stage0Rc verusSelfRc x86Rc wasmRc x86Digest wasmDigest : Nat) :
    ¬ OuroborosFixedPoint gen G0Sound admits specSound wireMagic false
        stage0Rc verusSelfRc x86Rc wasmRc x86Digest wasmDigest := by
  intro h
  exact Bool.false_ne_true h.2.2.2.1

/-- Refutation 2b: Bypassing code-binding (`codeBound = false`) also refutes `StoreDagNodeSpec`. -/
theorem neg_store_dag_node_code_binding_bypass_refuted
    (specId stackBytes stepBound ctLevel : Nat)
    (wireMagic admittedExecBytes slotExecBytes : List UInt8)
    (proofReplayed storePresent digestMatch dagLinked revoked : Bool) :
    ¬ StoreDagNodeSpec specId stackBytes stepBound ctLevel
        wireMagic admittedExecBytes slotExecBytes
        proofReplayed storePresent digestMatch dagLinked revoked false := by
  intro h
  exact Bool.false_ne_true h.2.1

/-- Refutation 3: Widening `v_blake3`'s stack bound (`8 B -> 3000 B`) inside the 6-node
    Ouroboros Verifier DAG breaks BOTH `SubgraphRefines` and the `4096 B` ABI stack cap. -/
theorem neg_ouroboros_stack_widening_refuted :
    ¬ SubgraphRefines [ouroborosNodeBlake3Gen1] [(1, 3000, 370, 2)] ∧
    ¬ (dagTotalStack ((1, 3000, 370, 2) :: ouroborosVerifierDagSuffix) ≤ 4096) := by
  refine ⟨?_, by decide⟩
  intro h
  have hStk : 3000 ≤ 8 := h.2.1
  omega

/-- Refutation 4: Downgrading `v_blake3`'s constant-time level (`2 -> 1`) inside the 6-node
    Ouroboros Verifier DAG breaks BOTH `SubgraphRefines` and the `CT ≥ 2` verifier floor. -/
theorem neg_ouroboros_ct_downgrade_refuted :
    ¬ SubgraphRefines [ouroborosNodeBlake3Gen1] [(1, 8, 370, 1)] ∧
    ¬ (dagMinCt ((1, 8, 370, 1) :: ouroborosVerifierDagSuffix) ≥ 2) := by
  refine ⟨?_, by decide⟩
  intro h
  have hCt : 1 ≥ 2 := h.2.2.2
  omega

/-- Refutation 5: Any divergence across the 4 independent Ouroboros verifiers
    (Stage0 C89 vs Verus `noble-pcc-self` vs x86-64 vs WASM verdicts or digests)
    unconditionally refutes `FourWayOuroborosParity`. -/
theorem neg_ouroboros_four_way_divergence_refuted
    (stage0Rc verusSelfRc x86Rc wasmRc x86Digest wasmDigest : Nat)
    (hDiv : stage0Rc ≠ verusSelfRc ∨ x86Rc ≠ wasmRc ∨ x86Digest ≠ wasmDigest) :
    ¬ FourWayOuroborosParity stage0Rc verusSelfRc x86Rc wasmRc x86Digest wasmDigest := by
  intro ⟨_h0, h1, h2, h3, h4, _hPos⟩
  rcases hDiv with hSv | hRc | hDig
  · exact hSv h1.symm
  · exact hRc (h2.trans h3.symm)
  · exact hDig h4

end NobleOuroborosDagFunctor
