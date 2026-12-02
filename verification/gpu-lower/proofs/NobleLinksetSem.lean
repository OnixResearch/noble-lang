/-
  NobleLinksetSem.lean — Trusted Reflective Linkset Checker & Compositional Semantics (D1)

  Standalone pure Lean 4.35 module (zero external imports, zero `sorryAx`, zero native axioms,
  permitted axioms ⊆ `["propext", "Classical.choice", "Quot.sound"]`).

  Implements the joint Fable + Astra D1 Trusted Linkset Checker (`noble-linkset/v1` &
  `noble-repr/v1`):
    - Balanced indexed binary trees (`IdxTree`, `NatBST`) giving O(V log V) kernel reduction
      and O(log V) stack depth under strict 8 MB `nanoda_bin` (`ulimit -s 8192`).
    - Structural-recursion reflective `Linkset.checkLocked` (C1–C4, C6–C7),
      `Linkset.authorizeNow` (C5), and `Linkset.check = checkLocked && authorizeNow`.
    - Flagship theorems:
        * `linkset_check_sound` (rank-inductive compositional soundness using ONLY exported
          callee contracts — never unfolding callee instruction traces — yielding
          `RootSatisfies ∧ StackSafe ∧ CoherentStateOrigins ∧ DelegatedCapsSafe`)
        * `swap_leaf_preserves_check` (leaf replacement under `abi(n') ⊑ abi(n)` preserves
          `check = true` and reuses every caller's `CertHolds` with ZERO caller re-proving)
        * `linkset_check_all_reachable`, `linkset_check_admitted`,
          `linkset_check_resources_bounded`
    - Concrete positive witnesses (`shared_state_diamond_accepted`,
      `independent_origins_accepted`, `leaf_swap_concrete_accepted`) and ALL 15 fail-closed
      negative controls proved `= false` by `rfl`.
-/

namespace NobleLinksetSem

/-! ## Section 1: Balanced Indexed Tree (`IdxTree`) and Keyed BST (`NatBST`) -/

/-- Balanced indexed binary tree storing elements at positions `0 .. size - 1`
    with `O(log V)` random access and `O(log V)` recursion depth in kernel reduction. -/
inductive IdxTree (α : Type) where
  | empty
  | leaf (val : α)
  | branch (leftCount totalCount : Nat) (left right : IdxTree α)
  deriving Repr, DecidableEq

namespace IdxTree

def size {α : Type} : IdxTree α → Nat
  | .empty => 0
  | .leaf _ => 1
  | .branch _ tc _ _ => tc

def exactSize {α : Type} : IdxTree α → Nat
  | .empty => 0
  | .leaf _ => 1
  | .branch _ _ l r => l.exactSize + r.exactSize

def wellSized {α : Type} : IdxTree α → Bool
  | .empty => true
  | .leaf _ => true
  | .branch lc tc l r =>
      (lc == l.size) && (tc == l.size + r.size) && l.wellSized && r.wellSized

def get? {α : Type} : IdxTree α → Nat → Option α
  | .empty, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ + 1 => none
  | .branch lc _ l r, i =>
      if i < lc then l.get? i else r.get? (i - lc)

def setAt {α : Type} : IdxTree α → Nat → α → IdxTree α
  | .empty, _, _ => .empty
  | .leaf _, 0, v => .leaf v
  | .leaf a, _ + 1, _ => .leaf a
  | .branch lc tc l r, i, v =>
      if i < lc then .branch lc tc (l.setAt i v) r
      else .branch lc tc l (r.setAt (i - lc) v)

def allIdx {α : Type} (p : Nat → α → Bool) (base : Nat) : IdxTree α → Bool
  | .empty => true
  | .leaf a => p base a
  | .branch lc _ l r => l.allIdx p base && r.allIdx p (base + lc)

def sumNat {α : Type} (f : α → Nat) : IdxTree α → Nat
  | .empty => 0
  | .leaf a => f a
  | .branch _ _ l r => l.sumNat f + r.sumNat f

/-- Checks strict sortedness in O(V) time and O(log V) stack depth, returning
    `some none` for an empty tree and `some (some (minElem, maxElem))` for a
    non-empty strictly-sorted tree. -/
def checkStrictlySorted {α : Type} (lt : α → α → Bool) : IdxTree α → Option (Option (α × α))
  | .empty => some none
  | .leaf a => some (some (a, a))
  | .branch _ _ l r =>
      match l.checkStrictlySorted lt, r.checkStrictlySorted lt with
      | some none, some rr => some rr
      | some ll, some none => some ll
      | some (some (lmin, lmax)), some (some (rmin, rmax)) =>
          if lt lmax rmin then some (some (lmin, rmax)) else none
      | _, _ => none

/-- Helper to construct a balanced `IdxTree` from a small `List` via pure structural recursion
    so concrete linkset examples reduce directly by `rfl`. -/
def pairUp {α : Type} : List (IdxTree α) → List (IdxTree α)
  | [] => []
  | [t] => [t]
  | t1 :: t2 :: rest =>
      .branch t1.size (t1.size + t2.size) t1 t2 :: pairUp rest

def mergeLoop {α : Type} : Nat → List (IdxTree α) → IdxTree α
  | _, [] => .empty
  | _, [t] => t
  | 0, t :: _ => t
  | fuel + 1, ts => mergeLoop fuel (pairUp ts)

def ofList {α : Type} (xs : List α) : IdxTree α :=
  mergeLoop xs.length (xs.map IdxTree.leaf)

theorem get?_lt_size {α : Type} :
    ∀ {t : IdxTree α} {i : Nat} {a : α},
      t.wellSized = true → t.get? i = some a → i < t.size
  | .empty, _, _, _, h => by simp [get?] at h
  | .leaf _, 0, _, _, _ => by simp [size]
  | .leaf _, _ + 1, _, _, h => by simp [get?] at h
  | .branch lc tc l r, i, a, hws, hg => by
      simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hws
      rcases hws with ⟨⟨⟨hlc, htc⟩, hwl⟩, hwr⟩
      simp only [get?] at hg
      simp only [size]
      by_cases hlt : i < lc
      · rw [ite_eq_left hlt] at hg
        have hi := get?_lt_size hwl hg
        omega
      · rw [ite_eq_right hlt] at hg
        have hi := get?_lt_size hwr hg
        omega

theorem allIdx_sound {α : Type} {p : Nat → α → Bool} :
    ∀ {t : IdxTree α} {base i : Nat} {a : α},
      t.wellSized = true → t.allIdx p base = true →
      t.get? i = some a → p (base + i) a = true
  | .empty, _, _, _, _, _, h => by simp [get?] at h
  | .leaf x, base, 0, a, _, hall, hg => by
      simp [get?] at hg
      subst hg
      simpa [allIdx] using hall
  | .leaf _, _, _ + 1, _, _, _, h => by simp [get?] at h
  | .branch lc tc l r, base, i, a, hws, hall, hg => by
      simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hws
      rcases hws with ⟨⟨⟨hlc, _⟩, hwl⟩, hwr⟩
      simp only [allIdx, Bool.and_eq_true] at hall
      rcases hall with ⟨hl, hr⟩
      simp only [get?] at hg
      by_cases hlt : i < lc
      · rw [ite_eq_left hlt] at hg
        exact allIdx_sound hwl hl hg
      · rw [ite_eq_right hlt] at hg
        have hres := allIdx_sound hwr hr hg
        have heq : base + lc + (i - lc) = base + i := by omega
        rwa [heq] at hres

theorem setAt_size {α : Type} :
    ∀ (t : IdxTree α) (i : Nat) (v : α), (t.setAt i v).size = t.size
  | .empty, _, _ => rfl
  | .leaf _, 0, _ => rfl
  | .leaf _, _ + 1, _ => rfl
  | .branch lc tc l r, i, v => by
      simp only [setAt]
      split <;> rfl

theorem setAt_wellSized {α : Type} :
    ∀ {t : IdxTree α} {i : Nat} {v : α},
      t.wellSized = true → (t.setAt i v).wellSized = true
  | .empty, _, _, _ => rfl
  | .leaf _, 0, _, _ => rfl
  | .leaf _, _ + 1, _, _ => rfl
  | .branch lc tc l r, i, v, hws => by
      simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hws
      rcases hws with ⟨⟨⟨hlc, htc⟩, hwl⟩, hwr⟩
      simp only [setAt]
      by_cases hlt : i < lc
      · rw [ite_eq_left hlt]
        simp only [wellSized, Bool.and_eq_true, beq_iff_eq, setAt_size]
        exact ⟨⟨⟨hlc, htc⟩, setAt_wellSized hwl⟩, hwr⟩
      · rw [ite_eq_right hlt]
        simp only [wellSized, Bool.and_eq_true, beq_iff_eq, setAt_size]
        exact ⟨⟨⟨hlc, htc⟩, hwl⟩, setAt_wellSized hwr⟩

theorem setAt_get?_same {α : Type} :
    ∀ {t : IdxTree α} {i : Nat} {a v : α},
      t.wellSized = true → t.get? i = some a → (t.setAt i v).get? i = some v
  | .empty, _, _, _, _, h => by simp [get?] at h
  | .leaf _, 0, _, _, _, _ => rfl
  | .leaf _, _ + 1, _, _, _, h => by simp [get?] at h
  | .branch lc tc l r, i, a, v, hws, hg => by
      simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hws
      rcases hws with ⟨⟨_, hwl⟩, hwr⟩
      simp only [get?] at hg
      simp only [setAt]
      by_cases hlt : i < lc
      · rw [ite_eq_left hlt] at hg
        rw [ite_eq_left hlt]
        simp only [get?, ite_eq_left hlt]
        exact setAt_get?_same hwl hg
      · rw [ite_eq_right hlt] at hg
        rw [ite_eq_right hlt]
        simp only [get?, ite_eq_right hlt]
        exact setAt_get?_same hwr hg

theorem setAt_get?_ne {α : Type} :
    ∀ {t : IdxTree α} {i j : Nat} {v : α},
      i ≠ j → (t.setAt i v).get? j = t.get? j
  | .empty, _, _, _, _ => rfl
  | .leaf a, 0, 0, _, hne => False.elim (hne rfl)
  | .leaf a, 0, _ + 1, _, _ => rfl
  | .leaf a, _ + 1, _, _, _ => rfl
  | .branch lc tc l r, i, j, v, hne => by
      simp only [setAt]
      by_cases hi : i < lc
      · rw [ite_eq_left hi]
        simp only [get?]
        by_cases hj : j < lc
        · rw [ite_eq_left hj, ite_eq_left hj]
          exact setAt_get?_ne hne
        · rw [ite_eq_right hj, ite_eq_right hj]
      · rw [ite_eq_right hi]
        simp only [get?]
        by_cases hj : j < lc
        · rw [ite_eq_left hj, ite_eq_left hj]
        · rw [ite_eq_right hj, ite_eq_right hj]
          have hne' : i - lc ≠ j - lc := by omega
          exact setAt_get?_ne hne'

theorem setAt_allIdx {α : Type} {p : Nat → α → Bool} :
    ∀ {t : IdxTree α} {base k : Nat} {v : α},
      t.allIdx p base = true →
      p (base + k) v = true →
      (t.setAt k v).allIdx p base = true
  | .empty, _, _, _, _, _ => rfl
  | .leaf a, base, 0, v, _, hp => by simpa [setAt, allIdx] using hp
  | .leaf a, base, _ + 1, _, hall, _ => hall
  | .branch lc tc l r, base, k, v, hall, hp => by
      simp only [allIdx, Bool.and_eq_true] at hall
      rcases hall with ⟨hl, hr⟩
      simp only [setAt]
      by_cases hk : k < lc
      · rw [ite_eq_left hk]
        simp only [allIdx, Bool.and_eq_true]
        exact ⟨setAt_allIdx hl hp, hr⟩
      · rw [ite_eq_right hk]
        simp only [allIdx, Bool.and_eq_true]
        have hp' : p (base + lc + (k - lc)) v = true := by
          have heq : base + lc + (k - lc) = base + k := by omega
          rwa [heq]
        exact ⟨hl, setAt_allIdx hr hp'⟩

theorem setAt_allIdx_ext {α : Type} {p p' : Nat → α → Bool} :
    ∀ {t : IdxTree α} {base k : Nat} {v : α},
      t.wellSized = true →
      t.allIdx p base = true →
      (∀ i a, t.get? i = some a → i ≠ k → p (base + i) a = true → p' (base + i) a = true) →
      p' (base + k) v = true →
      (t.setAt k v).allIdx p' base = true
  | .empty, _, _, _, _, _, _, _ => rfl
  | .leaf a, base, 0, v, _, _, _, hp' => by simpa [setAt, allIdx] using hp'
  | .leaf a, base, k + 1, _, _, hall, hstep, _ => by
      simp only [setAt, allIdx]
      have hne : (0 : Nat) ≠ k + 1 := by omega
      exact hstep 0 a rfl hne (by simpa [allIdx] using hall)
  | .branch lc tc l r, base, k, v, hws, hall, hstep, hp' => by
      simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hws
      rcases hws with ⟨⟨⟨hlc, _⟩, hwl⟩, hwr⟩
      simp only [allIdx, Bool.and_eq_true] at hall
      rcases hall with ⟨hl, hr⟩
      simp only [setAt]
      by_cases hk : k < lc
      · rw [ite_eq_left hk]
        simp only [allIdx, Bool.and_eq_true]
        refine ⟨setAt_allIdx_ext hwl hl ?_ hp', ?_⟩
        · intro i a hgi hne hpi
          have hgi' : (IdxTree.branch lc tc l r).get? i = some a := by
            have hi : i < lc := hlc ▸ get?_lt_size hwl hgi
            simp [get?, ite_eq_left hi, hgi]
          exact hstep i a hgi' hne hpi
        · -- right subtree unchanged, just map p -> p'
          have hr' : ∀ {rt : IdxTree α} {rb : Nat},
              rt.wellSized = true → rt.allIdx p rb = true →
              (∀ j b, rt.get? j = some b → p (rb + j) b = true → p' (rb + j) b = true) →
              rt.allIdx p' rb = true := by
            intro rt
            induction rt with
            | empty => intros; rfl
            | leaf b =>
              intro rb _ h1 h2
              simpa [allIdx] using h2 0 b rfl (by simpa [allIdx] using h1)
            | branch rlc rtc rl rr ihl ihr =>
              intro rb hrws h1 h2
              simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hrws
              rcases hrws with ⟨⟨⟨hrlc, _⟩, hrwl⟩, hrwr⟩
              simp only [allIdx, Bool.and_eq_true] at h1 ⊢
              refine ⟨ihl hrwl h1.1 ?_, ihr hrwr h1.2 ?_⟩
              · intro j b hgj hpj
                have hj : j < rlc := hrlc ▸ get?_lt_size hrwl hgj
                exact h2 j b (by simp [get?, ite_eq_left hj, hgj]) hpj
              · intro j b hgj hpj
                have hgt : ¬ (rlc + j < rlc) := by omega
                have hsub : rlc + j - rlc = j := by omega
                have heq : rb + (rlc + j) = rb + rlc + j := by omega
                rw [← heq]
                exact h2 (rlc + j) b (by simp [get?, ite_eq_right hgt, hsub, hgj]) (by rwa [heq])
          exact hr' hwr hr (fun j b hgj hpj => by
            have hgt : ¬ (lc + j < lc) := by omega
            have hsub : lc + j - lc = j := by omega
            have hne : lc + j ≠ k := by omega
            have heq : base + (lc + j) = base + lc + j := by omega
            rw [← heq]
            exact hstep (lc + j) b (by simp [get?, ite_eq_right hgt, hsub, hgj]) hne (by rwa [heq]))
      · rw [ite_eq_right hk]
        simp only [allIdx, Bool.and_eq_true]
        have hl' : ∀ {lt : IdxTree α} {lb : Nat},
            lt.wellSized = true → lt.allIdx p lb = true →
            (∀ j b, lt.get? j = some b → p (lb + j) b = true → p' (lb + j) b = true) →
            lt.allIdx p' lb = true := by
          intro lt
          induction lt with
          | empty => intros; rfl
          | leaf b =>
            intro lb _ h1 h2
            simpa [allIdx] using h2 0 b rfl (by simpa [allIdx] using h1)
          | branch llc ltc ll lr ihl ihr =>
            intro lb hlws h1 h2
            simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hlws
            rcases hlws with ⟨⟨⟨hllc, _⟩, hlwl⟩, hlwr⟩
            simp only [allIdx, Bool.and_eq_true] at h1 ⊢
            refine ⟨ihl hlwl h1.1 ?_, ihr hlwr h1.2 ?_⟩
            · intro j b hgj hpj
              have hj : j < llc := hllc ▸ get?_lt_size hlwl hgj
              exact h2 j b (by simp [get?, ite_eq_left hj, hgj]) hpj
            · intro j b hgj hpj
              have hgt : ¬ (llc + j < llc) := by omega
              have hsub : llc + j - llc = j := by omega
              have heq : lb + (llc + j) = lb + llc + j := by omega
              rw [← heq]
              exact h2 (llc + j) b (by simp [get?, ite_eq_right hgt, hsub, hgj]) (by rwa [heq])
        refine ⟨hl' hwl hl ?_, setAt_allIdx_ext hwr hr ?_ ?_⟩
        · intro j b hgj hpj
          have hj : j < lc := hlc ▸ get?_lt_size hwl hgj
          have hne : j ≠ k := by omega
          exact hstep j b (by simp [get?, ite_eq_left hj, hgj]) hne hpj
        · intro j b hgj hne hpj
          have hgt : ¬ (lc + j < lc) := by omega
          have hsub : lc + j - lc = j := by omega
          have hne' : lc + j ≠ k := by omega
          have heq : base + (lc + j) = base + lc + j := by omega
          rw [← heq]
          exact hstep (lc + j) b (by simp [get?, ite_eq_right hgt, hsub, hgj]) hne' (by rwa [heq])
        · have heq : base + lc + (k - lc) = base + k := by omega
          rwa [heq]

theorem setAt_sumNat_le {α : Type} (f : α → Nat) :
    ∀ {t : IdxTree α} {k : Nat} {a v : α},
      t.get? k = some a → f v ≤ f a →
      (t.setAt k v).sumNat f ≤ t.sumNat f
  | .empty, _, _, _, h, _ => by simp [get?] at h
  | .leaf x, 0, a, v, hg, hle => by
      simp [get?] at hg
      subst hg
      simpa [setAt, sumNat] using hle
  | .leaf _, _ + 1, _, _, h, _ => by simp [get?] at h
  | .branch lc tc l r, k, a, v, hg, hle => by
      simp only [get?] at hg
      simp only [setAt]
      by_cases hk : k < lc
      · rw [ite_eq_left hk] at hg
        rw [ite_eq_left hk]
        simp only [sumNat]
        have hl := setAt_sumNat_le f hg hle
        omega
      · rw [ite_eq_right hk] at hg
        rw [ite_eq_right hk]
        simp only [sumNat]
        have hr := setAt_sumNat_le f hg hle
        omega

theorem setAt_sumNat_eq {α : Type} (f : α → Nat) :
    ∀ {t : IdxTree α} {k : Nat} {a v : α},
      t.get? k = some a → f v = f a →
      (t.setAt k v).sumNat f = t.sumNat f
  | .empty, _, _, _, h, _ => by simp [get?] at h
  | .leaf x, 0, a, v, hg, heq => by
      simp [get?] at hg
      subst hg
      simpa [setAt, sumNat] using heq
  | .leaf _, _ + 1, _, _, h, _ => by simp [get?] at h
  | .branch lc tc l r, k, a, v, hg, heq => by
      simp only [get?] at hg
      simp only [setAt]
      by_cases hk : k < lc
      · rw [ite_eq_left hk] at hg
        rw [ite_eq_left hk]
        simp only [sumNat, setAt_sumNat_eq f hg heq]
      · rw [ite_eq_right hk] at hg
        rw [ite_eq_right hk]
        simp only [sumNat, setAt_sumNat_eq f hg heq]

/-- Replacing element `k` with `v` that has identical sort key preserves `checkStrictlySorted`. -/
theorem setAt_checkStrictlySorted_keyEq {α : Type} (key : α → Nat) :
    ∀ {t : IdxTree α} {k : Nat} {a v : α},
      t.get? k = some a →
      key v = key a →
      (t.checkStrictlySorted (fun x y => key x < key y)).isSome = true →
      ((t.setAt k v).checkStrictlySorted (fun x y => key x < key y)).isSome = true := by
  -- Stronger invariant: returns the exact same min/max keys.
  suffices hstrong : ∀ (t : IdxTree α) (k : Nat) (a v : α),
      t.get? k = some a →
      key v = key a →
      ∀ mn mx,
        t.checkStrictlySorted (fun x y => key x < key y) = some (some (mn, mx)) →
        ∃ mn' mx',
          (t.setAt k v).checkStrictlySorted (fun x y => key x < key y) = some (some (mn', mx')) ∧
          key mn' = key mn ∧ key mx' = key mx by
    intro t k a v hg hkeq hs
    cases hcs : t.checkStrictlySorted (fun x y => key x < key y) with
    | none => simp [hcs] at hs
    | some opt =>
      cases opt with
      | none =>
        -- empty tree cannot have get? k = some a
        cases t with
        | empty => simp [get?] at hg
        | leaf _ => simp [checkStrictlySorted] at hcs
        | branch lc tc l r =>
          -- Impossible for non-empty element to exist in empty-returning tree,
          -- handle directly by induction below.
          exfalso
          have hempty : ∀ {u : IdxTree α},
              u.checkStrictlySorted (fun x y => key x < key y) = some none →
              ∀ j, u.get? j = none := by
            intro u
            induction u with
            | empty => intro _ _; rfl
            | leaf _ => intro h; simp [checkStrictlySorted] at h
            | branch ulc utc ul ur ihl ihr =>
              intro h j
              simp only [checkStrictlySorted] at h
              cases hl : ul.checkStrictlySorted (fun x y => key x < key y) with
              | none => simp [hl] at h
              | some ol =>
                cases hr : ur.checkStrictlySorted (fun x y => key x < key y) with
                | none => simp [hl, hr] at h
                | some orr =>
                  cases ol with
                  | none =>
                    cases orr with
                    | none =>
                      simp only [get?]
                      split
                      · exact ihl hl j
                      · exact ihr hr (j - ulc)
                    | some _ => simp [hl, hr] at h
                  | some _ =>
                    cases orr with
                    | none => simp [hl, hr] at h
                    | some _ =>
                      simp only [hl, hr] at h
                      split at h <;> simp at h
          rw [hempty hcs k] at hg
          cases hg
      | some pair =>
        rcases hstrong t k a v hg hkeq pair.1 pair.2 hcs with ⟨mn', mx', hcs', _, _⟩
        simp [hcs']
  intro t
  induction t with
  | empty => intro _ _ _ hg; simp [get?] at hg
  | leaf x =>
    intro k a v hg hkeq mn mx hcs
    cases k with
    | zero =>
      simp [get?] at hg; subst hg
      simp [checkStrictlySorted] at hcs
      rcases hcs with ⟨rfl, rfl⟩
      exact ⟨v, v, rfl, hkeq, hkeq⟩
    | succ _ => simp [get?] at hg
  | branch lc tc l r ihl ihr =>
    intro k a v hg hkeq mn mx hcs
    simp only [get?] at hg
    simp only [checkStrictlySorted] at hcs
    cases hl : l.checkStrictlySorted (fun x y => key x < key y) with
    | none => simp [hl] at hcs
    | some ol =>
      cases hr : r.checkStrictlySorted (fun x y => key x < key y) with
      | none => simp [hl, hr] at hcs
      | some orr =>
        by_cases hk : k < lc
        · rw [ite_eq_left hk] at hg
          cases ol with
          | none =>
            exfalso
            have hempty : ∀ {u : IdxTree α},
                u.checkStrictlySorted (fun x y => key x < key y) = some none →
                ∀ j, u.get? j = none := by
              intro u
              induction u with
              | empty => intro _ _; rfl
              | leaf _ => intro h; simp [checkStrictlySorted] at h
              | branch ulc utc ul ur ihl' ihr' =>
                intro h j
                simp only [checkStrictlySorted] at h
                cases h1 : ul.checkStrictlySorted (fun x y => key x < key y) with
                | none => simp [h1] at h
                | some o1 =>
                  cases h2 : ur.checkStrictlySorted (fun x y => key x < key y) with
                  | none => simp [h1, h2] at h
                  | some o2 =>
                    cases o1 with
                    | none =>
                      cases o2 with
                      | none =>
                        simp only [get?]
                        split
                        · exact ihl' h1 j
                        · exact ihr' h2 (j - ulc)
                      | some _ => simp [h1, h2] at h
                    | some _ =>
                      cases o2 with
                      | none => simp [h1, h2] at h
                      | some _ =>
                        simp only [h1, h2] at h
                        split at h <;> simp at h
            rw [hempty hl k] at hg
            cases hg
          | some lpair =>
            rcases ihl k a v hg hkeq lpair.1 lpair.2 hl with ⟨lmin', lmax', hl', hmin, hmax⟩
            cases orr with
            | none =>
              simp [hl, hr] at hcs
              rcases hcs with ⟨rfl, rfl⟩
              refine ⟨lmin', lmax', ?_, hmin, hmax⟩
              simp [setAt, ite_eq_left hk, checkStrictlySorted, hl', hr]
            | some rpair =>
              simp only [hl, hr] at hcs
              split at hcs
              · rename_i hlt
                simp at hcs
                rcases hcs with ⟨rfl, rfl⟩
                refine ⟨lmin', rpair.2, ?_, hmin, rfl⟩
                have hlt' : (decide (key lmax' < key rpair.1)) = true := by
                  rw [hmax]; exact hlt
                simp [setAt, ite_eq_left hk, checkStrictlySorted, hl', hr, hlt']
              · simp at hcs
        · rw [ite_eq_right hk] at hg
          cases orr with
          | none =>
            exfalso
            have hempty : ∀ {u : IdxTree α},
                u.checkStrictlySorted (fun x y => key x < key y) = some none →
                ∀ j, u.get? j = none := by
              intro u
              induction u with
              | empty => intro _ _; rfl
              | leaf _ => intro h; simp [checkStrictlySorted] at h
              | branch ulc utc ul ur ihl' ihr' =>
                intro h j
                simp only [checkStrictlySorted] at h
                cases h1 : ul.checkStrictlySorted (fun x y => key x < key y) with
                | none => simp [h1] at h
                | some o1 =>
                  cases h2 : ur.checkStrictlySorted (fun x y => key x < key y) with
                  | none => simp [h1, h2] at h
                  | some o2 =>
                    cases o1 with
                    | none =>
                      cases o2 with
                      | none =>
                        simp only [get?]
                        split
                        · exact ihl' h1 j
                        · exact ihr' h2 (j - ulc)
                      | some _ => simp [h1, h2] at h
                    | some _ =>
                      cases o2 with
                      | none => simp [h1, h2] at h
                      | some _ =>
                        simp only [h1, h2] at h
                        split at h <;> simp at h
            rw [hempty hr (k - lc)] at hg
            cases hg
          | some rpair =>
            rcases ihr (k - lc) a v hg hkeq rpair.1 rpair.2 hr with ⟨rmin', rmax', hr', hmin, hmax⟩
            cases ol with
            | none =>
              simp [hl, hr] at hcs
              rcases hcs with ⟨rfl, rfl⟩
              refine ⟨rmin', rmax', ?_, hmin, hmax⟩
              simp [setAt, ite_eq_right hk, checkStrictlySorted, hl, hr']
            | some lpair =>
              simp only [hl, hr] at hcs
              split at hcs
              · rename_i hlt
                simp at hcs
                rcases hcs with ⟨rfl, rfl⟩
                refine ⟨lpair.1, rmax', ?_, rfl, hmax⟩
                have hlt' : (decide (key lpair.2 < key rmin')) = true := by
                  rw [hmin]; exact hlt
                simp [setAt, ite_eq_right hk, checkStrictlySorted, hl, hr', hlt']
              · simp at hcs

end IdxTree

/-- Balanced binary search tree keyed by `Nat` for O(log N) lookup of distinct RX pages
    and canonical `StateOrigin → reprId` bindings. -/
inductive NatBST (α : Type) where
  | empty
  | node (size : Nat) (key : Nat) (val : α) (left right : NatBST α)
  deriving Repr, DecidableEq

namespace NatBST

def size {α : Type} : NatBST α → Nat
  | .empty => 0
  | .node s _ _ _ _ => s

def wellSized {α : Type} : NatBST α → Bool
  | .empty => true
  | .node s _ _ l r => (s == 1 + l.size + r.size) && l.wellSized && r.wellSized

def checkSortedBounds {α : Type} (lo hi : Option Nat) : NatBST α → Bool
  | .empty => true
  | .node _ k _ l r =>
      let okLo := match lo with | none => true | some m => m < k
      let okHi := match hi with | none => true | some m => k < m
      okLo && okHi && l.checkSortedBounds lo (some k) && r.checkSortedBounds (some k) hi

def lookup {α : Type} (target : Nat) : NatBST α → Option α
  | .empty => none
  | .node _ k v l r =>
      if target == k then some v
      else if target < k then l.lookup target
      else r.lookup target

def contains {α : Type} (target : Nat) (t : NatBST α) : Bool :=
  (t.lookup target).isSome

/-- Helper to construct a balanced `NatBST` from a strictly-sorted `List (Nat × α)` via pure
    structural recursion on fuel so concrete examples reduce directly by `rfl`. -/
def ofSortedListFuel {α : Type} : Nat → List (Nat × α) → NatBST α
  | 0, _ => .empty
  | _, [] => .empty
  | fuel + 1, xs =>
      let mid := xs.length / 2
      let leftList := xs.take mid
      match xs.drop mid with
      | [] => .empty
      | (k, v) :: rightList =>
          let l := ofSortedListFuel fuel leftList
          let r := ofSortedListFuel fuel rightList
          .node (1 + l.size + r.size) k v l r

def ofSortedList {α : Type} (xs : List (Nat × α)) : NatBST α :=
  ofSortedListFuel (xs.length + 1) xs

def ofSortedNats (xs : List Nat) : NatBST Unit :=
  ofSortedList (xs.map (fun k => (k, ())))

end NatBST

/-! ## Section 2: Canonical Linkset Schema (`noble-linkset/v1` & `noble-repr/v1`) -/

/-- Execution fabric targeted by an implementation artifact. Cross-fabric raw `call` is
    forbidden; heterogeneous fabrics communicate only through explicit wire ports. -/
inductive TargetFabric where
  | x86_64
  | aarch64
  | riscv64
  | wasm32
  | fpgaRtl
  | gpuPtx
  deriving Repr, DecidableEq

def TargetFabric.beq : TargetFabric → TargetFabric → Bool
  | .x86_64, .x86_64 => true
  | .aarch64, .aarch64 => true
  | .riscv64, .riscv64 => true
  | .wasm32, .wasm32 => true
  | .fpgaRtl, .fpgaRtl => true
  | .gpuPtx, .gpuPtx => true
  | _, _ => false

instance : BEq TargetFabric where
  beq := TargetFabric.beq

/-- Honest pluggable verification tier declared by `impl_cert`. -/
inductive VerifyTier where
  | t1NativeBytes
  | t1RtlHardware
  | t2PortableBytecode
  | t3AccelIr
  deriving Repr, DecidableEq

def VerifyTier.beq : VerifyTier → VerifyTier → Bool
  | .t1NativeBytes, .t1NativeBytes => true
  | .t1RtlHardware, .t1RtlHardware => true
  | .t2PortableBytecode, .t2PortableBytecode => true
  | .t3AccelIr, .t3AccelIr => true
  | _, _ => false

instance : BEq VerifyTier where
  beq := VerifyTier.beq

abbrev SiteId := Nat
abbrev StateOrigin := Nat

/-- Contract & ABI assumptions declared by a caller at one specific call site. -/
structure AssumedAbi where
  expectedContractId : String
  targetFabric : TargetFabric
  maxStackBytes : Nat
  allowedClobbers : List String
  stepGrade : Option Nat
  caps : List String
  oomSuccessRegion : Nat
  callerLiveStack : Nat
  callOverhead : Nat
  deriving Repr, DecidableEq

/-- A single resolved implementation node in a canonical linkset (`noble-linkset/v1`). -/
structure LinkNode where
  /-- Strictly increasing canonical sort key across `L.nodes` (C7). -/
  nodeKey : Nat
  implId : String
  contractId : String
  abiId : String
  targetFabric : TargetFabric
  tier : VerifyTier
  isaRequired : List String
  checkerId : String
  maxStackBytes : Nat
  liveStackBytes : Nat
  /-- Claimed peak stack usage of the call subgraph rooted at this node (C6). -/
  peakStackWitness : Nat
  clobbers : List String
  /-- Absent guarantee = `none` = unconstrained `⊤` (NEVER `0`!). -/
  stepGrade : Option Nat
  caps : List String
  /-- Lower bound of guaranteed OOM-free success region (`callee ≥ assumed` models `⊇`). -/
  oomSuccessRegion : Nat
  /-- Canonical `noble-repr/v1` hash covering layout + dictionary-op `spec_id`s (C4). -/
  reprId : Option String
  /-- Distinct 4 KB RX page IDs mapped by this node (strictly sorted, C6 & C7). -/
  rxPages : List Nat
  arenaBytes : Nat
  /-- Supplied strict topological rank: `rank(callee) < rank(caller)` on every edge (C3). -/
  rank : Nat
  /-- Shortest-path reachability depth from `rootIdx` (`0` iff root) (C1). -/
  reachDepth : Nat
  /-- Spanning-tree incoming edge index in `L.edges` (`none` iff root) (C1). -/
  reachParentEdge : Option Nat
  /-- Starting index of this node's contiguous outgoing edges in `L.edges` (C1). -/
  edgeStart : Nat
  calleeAssumptions : List (SiteId × AssumedAbi)
  deriving Repr, DecidableEq

/-- A directed call-site binding edge `(callerIdx, siteId) → calleeIdx`. -/
structure LinkEdge where
  callerIdx : Nat
  siteId : SiteId
  calleeIdx : Nat
  stateToken : Option StateOrigin
  deriving Repr, DecidableEq

/-- Runtime admission policy evaluated by `authorizeNow` (C5).
    Separated from immutable `Linkset` identity so revocations never alter `linkset_blake3`. -/
structure AdmitPolicy where
  allowedTiers : List VerifyTier
  bannedCheckers : List String
  revokedImpls : List String
  isaProfile : List String
  deriving Repr, DecidableEq

/-- Immutable data-only Linkset (`noble-linkset/v1`). -/
structure Linkset where
  rootIdx : Nat
  nodes : IdxTree LinkNode
  edges : IdxTree LinkEdge
  /-- Strictly-sorted BST of all distinct mapped 4 KB RX pages across the linkset (C6). -/
  distinctRxPages : NatBST Unit
  /-- Strictly-sorted BST binding each `StateOrigin` token to its single canonical `reprId` (C4). -/
  originReprs : NatBST String
  rxPageBudget : Nat
  heapBudget : Nat
  maxInstances : Nat
  deriving Repr, DecidableEq

/-! ## Section 3: Helper Predicates & Reflective Checker (C1–C7) -/

def listMemStr (x : String) : List String → Bool
  | [] => false
  | y :: ys => (x == y) || listMemStr x ys

def listSubsetStr : List String → List String → Bool
  | [], _ => true
  | x :: xs, ys => listMemStr x ys && listSubsetStr xs ys

def listMemTier (t : VerifyTier) : List VerifyTier → Bool
  | [] => false
  | x :: xs => (t == x) || listMemTier t xs

def listStrictlySortedNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && listStrictlySortedNat (b :: rest)

def sitesStrictlySorted : List (SiteId × AssumedAbi) → Bool
  | [] => true
  | [_] => true
  | (s1, _) :: (s2, a2) :: rest => (s1 < s2) && sitesStrictlySorted ((s2, a2) :: rest)

def lookupSite (sid : SiteId) : List (SiteId × AssumedAbi) → Option AssumedAbi
  | [] => none
  | (s, a) :: rest => if s == sid then some a else lookupSite sid rest

def allRxInDistinct (distinct : NatBST Unit) : List Nat → Bool
  | [] => true
  | pg :: pgs => distinct.contains pg && allRxInDistinct distinct pgs

theorem listMemStr_iff (x : String) :
    ∀ {ys : List String}, listMemStr x ys = true ↔ x ∈ ys
  | [] => by simp [listMemStr]
  | y :: ys => by
      simp only [listMemStr, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      rw [listMemStr_iff x]

theorem listSubsetStr_iff :
    ∀ {xs ys : List String}, listSubsetStr xs ys = true ↔ (∀ x ∈ xs, x ∈ ys)
  | [], _ => by simp [listSubsetStr]
  | x :: xs, ys => by
      simp only [listSubsetStr, Bool.and_eq_true, listMemStr_iff, List.mem_cons]
      rw [listSubsetStr_iff]
      constructor
      · intro ⟨hx, hxs⟩ z hz
        rcases hz with rfl | hz
        · exact hx
        · exact hxs z hz
      · intro h
        exact ⟨h x (Or.inl rfl), fun z hz => h z (Or.inr hz)⟩

theorem listSubsetStr_trans {xs ys zs : List String}
    (h1 : listSubsetStr xs ys = true) (h2 : listSubsetStr ys zs = true) :
    listSubsetStr xs zs = true := by
  rw [listSubsetStr_iff] at h1 h2 ⊢
  exact fun x hx => h2 x (h1 x hx)

theorem lookupSite_some_mem {sid : SiteId} {assumed : AssumedAbi} :
    ∀ {sites : List (SiteId × AssumedAbi)},
      lookupSite sid sites = some assumed → (sid, assumed) ∈ sites
  | [], h => by simp [lookupSite] at h
  | (s, a) :: rest, h => by
      simp only [lookupSite] at h
      by_cases heq : s == sid
      · rw [ite_eq_left heq] at h
        have hs : s = sid := beq_iff_eq.mp heq
        have ha : a = assumed := Option.some.inj h
        subst hs; subst ha
        exact List.Mem.head _
      · rw [ite_eq_right heq] at h
        exact List.Mem.tail _ (lookupSite_some_mem h)

/-- Strictly sorted `sites` guarantees at most one entry per `SiteId`, so membership
    implies `lookupSite` returns that exact `AssumedAbi`. -/
theorem sitesStrictlySorted_lt_all :
    ∀ {s1 : SiteId} {a1 : AssumedAbi} {rest : List (SiteId × AssumedAbi)},
      sitesStrictlySorted ((s1, a1) :: rest) = true →
      ∀ s2 a2, (s2, a2) ∈ rest → s1 < s2
  | _, _, [], _, _, _, h => by cases h
  | s1, a1, (s', a') :: rest, hss, s2, a2, hmem => by
      simp only [sitesStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hss
      rcases hss with ⟨hlt, hrest⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · have hs : s2 = s' := congrArg Prod.fst hhead
        rw [hs]
        exact hlt
      · have hlt2 := sitesStrictlySorted_lt_all hrest s2 a2 htail
        exact Nat.lt_trans hlt hlt2

theorem lookupSite_of_mem_sorted {sid : SiteId} {assumed : AssumedAbi} :
    ∀ {sites : List (SiteId × AssumedAbi)},
      sitesStrictlySorted sites = true →
      (sid, assumed) ∈ sites →
      lookupSite sid sites = some assumed
  | [], _, h => by cases h
  | (s, a) :: rest, hss, hmem => by
      simp only [lookupSite]
      rcases List.mem_cons.mp hmem with hhead | htail
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        simp
      · have hlt : s < sid := sitesStrictlySorted_lt_all hss sid assumed htail
        have hne : (s == sid) = false := by
          cases h : (s == sid) with
          | false => rfl
          | true =>
            have heq : s = sid := beq_iff_eq.mp h
            rw [heq] at hlt
            exact False.elim (Nat.lt_irrefl _ hlt)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hss' : sitesStrictlySorted rest = true := by
          cases rest with
          | nil => rfl
          | cons p ps =>
            simp only [sitesStrictlySorted, Bool.and_eq_true] at hss
            exact hss.2
        exact lookupSite_of_mem_sorted hss' htail

/-- Sparse step-grade subsumption:
    - If caller imposes no bound (`none`), any callee grade is accepted.
    - If caller requires `some b`, callee MUST supply `some a` with `a ≤ b`.
    - Absent guarantee (`none` = unconstrained `⊤`) FAILS closed when `some b` is required! -/
def stepSubsumes (actual assumed : Option Nat) : Bool :=
  match actual, assumed with
  | _, none => true
  | some a, some b => a <= b
  | none, some _ => false

theorem stepSubsumes_trans {a b c : Option Nat}
    (h1 : stepSubsumes a b = true) (h2 : stepSubsumes b c = true) :
    stepSubsumes a c = true := by
  cases a <;> cases b <;> cases c <;> simp [stepSubsumes] at h1 h2 ⊢
  exact Nat.le_trans h1 h2

/-- C2 Edge ABI Subsumption: `abi(callee) ⊑ assumed`. -/
def abiSubsumes (callee : LinkNode) (assumed : AssumedAbi) : Bool :=
  (callee.targetFabric == assumed.targetFabric) &&
  (callee.maxStackBytes <= assumed.maxStackBytes) &&
  listSubsetStr callee.clobbers assumed.allowedClobbers &&
  stepSubsumes callee.stepGrade assumed.stepGrade &&
  listSubsetStr callee.caps assumed.caps &&
  (assumed.oomSuccessRegion <= callee.oomSuccessRegion)

/-- Node-to-node ABI subsumption `abi(n') ⊑ abi(n)` used for zero-reproof leaf swaps. -/
def nodeAbiSubsumes (n' n : LinkNode) : Bool :=
  (n'.targetFabric == n.targetFabric) &&
  (n'.maxStackBytes <= n.maxStackBytes) &&
  listSubsetStr n'.clobbers n.clobbers &&
  stepSubsumes n'.stepGrade n.stepGrade &&
  listSubsetStr n'.caps n.caps &&
  (n.oomSuccessRegion <= n'.oomSuccessRegion)

private theorem TargetFabric.beq_trans {a b c : TargetFabric}
    (h1 : (a == b) = true) (h2 : (b == c) = true) : (a == c) = true := by
  cases a <;> cases b <;> cases c <;> simp [BEq.beq, TargetFabric.beq] at h1 h2 ⊢

private theorem TargetFabric.beq_symm {a b : TargetFabric}
    (h : (a == b) = true) : (b == a) = true := by
  cases a <;> cases b <;> simp [BEq.beq, TargetFabric.beq] at h ⊢

private theorem TargetFabric.beq_eq {a b : TargetFabric}
    (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp [BEq.beq, TargetFabric.beq] at h ⊢

theorem nodeAbiSubsumes_trans_assumed {n' n : LinkNode} {assumed : AssumedAbi}
    (hsub : nodeAbiSubsumes n' n = true)
    (hass : abiSubsumes n assumed = true) :
    abiSubsumes n' assumed = true := by
  simp only [nodeAbiSubsumes, Bool.and_eq_true, decide_eq_true_eq] at hsub
  simp only [abiSubsumes, Bool.and_eq_true, decide_eq_true_eq] at hass ⊢
  rcases hsub with ⟨⟨⟨⟨⟨hf1, hs1⟩, hc1⟩, hst1⟩, hcap1⟩, hoom1⟩
  rcases hass with ⟨⟨⟨⟨⟨hf2, hs2⟩, hc2⟩, hst2⟩, hcap2⟩, hoom2⟩
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact TargetFabric.beq_trans hf1 hf2
  · omega
  · exact listSubsetStr_trans hc1 hc2
  · exact stepSubsumes_trans hst1 hst2
  · exact listSubsetStr_trans hcap1 hcap2
  · omega

def edgeLt (e1 e2 : LinkEdge) : Bool :=
  (e1.callerIdx < e2.callerIdx) ||
  ((e1.callerIdx == e2.callerIdx) && (e1.siteId < e2.siteId))

/-- Checks every call site on node `nodeIdx` has a matching edge at `edgeStart + offset`,
    and that every capability delegated at that site belongs to the caller's own `caps`. -/
def checkNodeSites (edges : IdxTree LinkEdge) (nodeIdx : Nat) (callerCaps : List String)
    (edgeOffset : Nat) : List (SiteId × AssumedAbi) → Bool
  | [] => true
  | (sid, assumed) :: rest =>
      let edgeOk :=
        match edges.get? edgeOffset with
        | none => false
        | some e => (e.callerIdx == nodeIdx) && (e.siteId == sid)
      edgeOk && listSubsetStr assumed.caps callerCaps &&
      checkNodeSites edges nodeIdx callerCaps (edgeOffset + 1) rest

theorem checkNodeSites_sound {edges : IdxTree LinkEdge} {nodeIdx : Nat} {callerCaps : List String} :
    ∀ {offset : Nat} {sites : List (SiteId × AssumedAbi)},
      checkNodeSites edges nodeIdx callerCaps offset sites = true →
      ∀ sid assumed, (sid, assumed) ∈ sites →
        (∃ eIdx e, edges.get? eIdx = some e ∧ e.callerIdx = nodeIdx ∧ e.siteId = sid) ∧
        listSubsetStr assumed.caps callerCaps = true
  | _, [], _, _, _, hmem => by cases hmem
  | offset, (s, a) :: rest, hchk, sid, assumed, hmem => by
      simp only [checkNodeSites, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨heok, hcaps⟩, hrest⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        cases hg : edges.get? offset with
        | none => simp [hg] at heok
        | some e =>
          simp only [hg, Bool.and_eq_true, beq_iff_eq] at heok
          exact ⟨⟨offset, e, hg, heok.1, heok.2⟩, hcaps⟩
      · exact checkNodeSites_sound hrest sid assumed htail

/-- Per-node locked checks: C1 reachability & site coverage, C6 local stack & RX membership,
    and C7 local list sortedness. -/
def checkNodeLocked (L : Linkset) (idx : Nat) (n : LinkNode) : Bool :=
  let reachOk :=
    if idx == L.rootIdx then
      (n.reachDepth == 0) && (n.reachParentEdge == none)
    else
      match n.reachParentEdge with
      | none => false
      | some peIdx =>
          match L.edges.get? peIdx with
          | none => false
          | some pe =>
              if pe.calleeIdx == idx then
                match L.nodes.get? pe.callerIdx with
                | none => false
                | some parent => n.reachDepth == parent.reachDepth + 1
              else false
  let stackOk :=
    (n.liveStackBytes <= n.peakStackWitness) && (n.peakStackWitness <= n.maxStackBytes)
  let sitesOk :=
    sitesStrictlySorted n.calleeAssumptions &&
    checkNodeSites L.edges idx n.caps n.edgeStart n.calleeAssumptions
  let rxOk :=
    listStrictlySortedNat n.rxPages && allRxInDistinct L.distinctRxPages n.rxPages
  reachOk && stackOk && sitesOk && rxOk

/-- Per-edge locked checks: C1 validity, C2 subsumption + fabric + contract + delegated caps,
    C3 strict rank, C4 stateful `reprId` coherence, and C6 nested-sum / sibling-max stack. -/
def checkEdgeLocked (L : Linkset) (_eIdx : Nat) (e : LinkEdge) : Bool :=
  match L.nodes.get? e.callerIdx, L.nodes.get? e.calleeIdx with
  | some caller, some callee =>
      match lookupSite e.siteId caller.calleeAssumptions with
      | none => false
      | some assumed =>
          let c2 :=
            (callee.contractId == assumed.expectedContractId) &&
            (caller.targetFabric == callee.targetFabric) &&
            abiSubsumes callee assumed &&
            listSubsetStr assumed.caps caller.caps
          let c3 := callee.rank < caller.rank
          let c4 :=
            match e.stateToken with
            | none => true
            | some tok =>
                match L.originReprs.lookup tok with
                | none => false
                | some reqRepr => callee.reprId == some reqRepr
          let c6 :=
            assumed.callerLiveStack + assumed.callOverhead + callee.peakStackWitness <=
              caller.peakStackWitness
          c2 && c3 && c4 && c6
  | _, _ => false

/-- C5 per-node admission policy check (tier, banned checker, revoked impl, ISA profile). -/
def policyAdmitsNode (policy : AdmitPolicy) (n : LinkNode) : Bool :=
  listMemTier n.tier policy.allowedTiers &&
  !(listMemStr n.checkerId policy.bannedCheckers) &&
  !(listMemStr n.implId policy.revokedImpls) &&
  listSubsetStr n.isaRequired policy.isaProfile

/-- Locked structural + mathematical linkset check (C1–C4, C6–C7).
    Completely independent of current runtime policy/revocations! -/
def Linkset.checkLocked (L : Linkset) : Bool :=
  let c7Trees :=
    L.nodes.wellSized &&
    L.edges.wellSized &&
    (L.nodes.checkStrictlySorted (fun a b => a.nodeKey < b.nodeKey)).isSome &&
    (L.edges.checkStrictlySorted edgeLt).isSome &&
    L.distinctRxPages.wellSized &&
    L.distinctRxPages.checkSortedBounds none none &&
    L.originReprs.wellSized &&
    L.originReprs.checkSortedBounds none none
  let c1Root := (L.nodes.get? L.rootIdx).isSome
  let c1EdgeCount :=
    L.edges.size == L.nodes.sumNat (fun n => n.calleeAssumptions.length)
  let cNodes := L.nodes.allIdx (checkNodeLocked L) 0
  let cEdges := L.edges.allIdx (checkEdgeLocked L) 0
  let c6Budgets :=
    (L.distinctRxPages.size <= L.rxPageBudget) &&
    (L.nodes.sumNat (fun n => n.arenaBytes) <= L.heapBudget) &&
    (L.nodes.size <= L.maxInstances)
  c7Trees && c1Root && c1EdgeCount && cNodes && cEdges && c6Budgets

/-- Runtime C5 admission check (`authorizeNow`): verifies hardware profile, allowed tiers,
    banned checkers, and fresh revocations WITHOUT mutating the locked linkset! -/
def Linkset.authorizeNow (L : Linkset) (policy : AdmitPolicy) : Bool :=
  L.nodes.allIdx (fun _ n => policyAdmitsNode policy n) 0

/-- Full reflective linkset check combining C1–C7 (`checkLocked && authorizeNow`). -/
def Linkset.check (L : Linkset) (policy : AdmitPolicy) : Bool :=
  L.checkLocked && L.authorizeNow policy

/-! ## Section 4: Compositional Semantics & Flagship Soundness Theorems -/

/-- `EdgeIn L e` holds when `e` appears at some index in `L.edges`. -/
def EdgeIn (L : Linkset) (e : LinkEdge) : Prop :=
  ∃ idx, L.edges.get? idx = some e

/-- Abstract modular PCC certificate for a single node `n`.
    `CertHolds ContractOK n` proves `ContractOK n` assuming ONLY that each call site
    `(siteId, assumed)` in `n.calleeAssumptions` is fulfilled by some callee `c` whose
    contract holds and whose ABI subsumes `assumed`.
    Crucially, `CertHolds` depends ONLY on `n` (never on `L` or callee instruction traces!). -/
def CertHolds (ContractOK : LinkNode → Prop) (n : LinkNode) : Prop :=
  (∀ site ∈ n.calleeAssumptions,
     ∃ callee : LinkNode,
       callee.contractId = site.2.expectedContractId ∧
       abiSubsumes callee site.2 = true ∧
       ContractOK callee) →
  ContractOK n

/-- Root node exists and satisfies its exported contract `ContractOK`. -/
def RootSatisfies (ContractOK : LinkNode → Prop) (L : Linkset) : Prop :=
  ∃ rootNode, L.nodes.get? L.rootIdx = some rootNode ∧ ContractOK rootNode

/-- Exact dynamic call-frame stack sum along any valid call chain starting at node `u`:
    - executing `u` alone uses `u.liveStackBytes`
    - calling `v` across edge `e` adds `assumed.callerLiveStack + assumed.callOverhead`
      to any dynamic stack height `b` of `v` (nested calls add; sequential siblings take max!). -/
inductive DynamicStack (L : Linkset) : Nat → Nat → Prop where
  | self (u : Nat) (nu : LinkNode) :
      L.nodes.get? u = some nu →
      DynamicStack L u nu.liveStackBytes
  | call (u v : Nat) (nu nv : LinkNode) (e : LinkEdge) (assumed : AssumedAbi) (b : Nat) :
      L.nodes.get? u = some nu →
      L.nodes.get? v = some nv →
      EdgeIn L e →
      e.callerIdx = u →
      e.calleeIdx = v →
      (e.siteId, assumed) ∈ nu.calleeAssumptions →
      DynamicStack L v b →
      DynamicStack L u (assumed.callerLiveStack + assumed.callOverhead + b)

/-- Every dynamic call path from `rootIdx` stays within `rootNode.maxStackBytes`. -/
def StackSafe (L : Linkset) : Prop :=
  ∀ rootNode, L.nodes.get? L.rootIdx = some rootNode →
    ∀ b, DynamicStack L L.rootIdx b → b ≤ rootNode.maxStackBytes

/-- Every two edges sharing a `StateOrigin` token target callees with the EXACT same
    concrete `reprId` (`some r`), preventing layout & dictionary-op incoherence while
    permitting independent state origins to use distinct `reprId`s. -/
def CoherentStateOrigins (L : Linkset) : Prop :=
  ∀ e1 e2 tok n1 n2,
    EdgeIn L e1 → EdgeIn L e2 →
    e1.stateToken = some tok → e2.stateToken = some tok →
    L.nodes.get? e1.calleeIdx = some n1 →
    L.nodes.get? e2.calleeIdx = some n2 →
    ∃ r, n1.reprId = some r ∧ n2.reprId = some r

/-- Per-edge delegated capability safety: every capability required by callee `nv` is
    explicitly granted on THAT call site `assumed.caps`, and `assumed.caps ⊆ caller.caps`
    (never unioned across diamond arms!). -/
def DelegatedCapsSafe (L : Linkset) : Prop :=
  ∀ e nu nv assumed,
    EdgeIn L e →
    L.nodes.get? e.callerIdx = some nu →
    L.nodes.get? e.calleeIdx = some nv →
    (e.siteId, assumed) ∈ nu.calleeAssumptions →
    (∀ cap ∈ nv.caps, cap ∈ assumed.caps) ∧
    (∀ cap ∈ assumed.caps, cap ∈ nu.caps)

/-- Directed reachability from `L.rootIdx` along edges in `L.edges`. -/
inductive Reachable (L : Linkset) : Nat → Prop where
  | root : Reachable L L.rootIdx
  | step (u v : Nat) (e : LinkEdge) :
      Reachable L u →
      EdgeIn L e →
      e.callerIdx = u →
      e.calleeIdx = v →
      Reachable L v

def AllReachable (L : Linkset) : Prop :=
  ∀ i n, L.nodes.get? i = some n → Reachable L i

def AllAdmitted (L : Linkset) (policy : AdmitPolicy) : Prop :=
  ∀ i n, L.nodes.get? i = some n → policyAdmitsNode policy n = true

def ResourcesBounded (L : Linkset) : Prop :=
  L.distinctRxPages.size ≤ L.rxPageBudget ∧
  L.nodes.sumNat (fun n => n.arenaBytes) ≤ L.heapBudget ∧
  L.nodes.size ≤ L.maxInstances ∧
  (∀ i n, L.nodes.get? i = some n → ∀ pg ∈ n.rxPages, L.distinctRxPages.contains pg = true)

/-- Every call edge connects nodes targeting the EXACT same execution fabric (no raw cross-fabric
    calls even if a call site declares the callee's fabric!). -/
def SameFabricEdges (L : Linkset) : Prop :=
  ∀ e nu nv,
    EdgeIn L e →
    L.nodes.get? e.callerIdx = some nu →
    L.nodes.get? e.calleeIdx = some nv →
    nu.targetFabric = nv.targetFabric

/-! ### Internal Decomposed Proof Lemmas (keeping nanoda_bin stack shallow!) -/

private structure LockedParts (L : Linkset) : Prop where
  nodesWs : L.nodes.wellSized = true
  edgesWs : L.edges.wellSized = true
  nodesSorted : (L.nodes.checkStrictlySorted (fun a b => a.nodeKey < b.nodeKey)).isSome = true
  edgesSorted : (L.edges.checkStrictlySorted edgeLt).isSome = true
  rxWs : L.distinctRxPages.wellSized = true
  rxSorted : L.distinctRxPages.checkSortedBounds none none = true
  origWs : L.originReprs.wellSized = true
  origSorted : L.originReprs.checkSortedBounds none none = true
  rootSome : (L.nodes.get? L.rootIdx).isSome = true
  edgeCount : L.edges.size = L.nodes.sumNat (fun n => n.calleeAssumptions.length)
  nodesOk : L.nodes.allIdx (checkNodeLocked L) 0 = true
  edgesOk : L.edges.allIdx (checkEdgeLocked L) 0 = true
  rxBudget : L.distinctRxPages.size ≤ L.rxPageBudget
  heapBudget : L.nodes.sumNat (fun n => n.arenaBytes) ≤ L.heapBudget
  maxInst : L.nodes.size ≤ L.maxInstances

private theorem unpack_checkLocked {L : Linkset} (h : L.checkLocked = true) : LockedParts L := by
  simp only [Linkset.checkLocked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, ⟨⟨h13, h14⟩, h15⟩⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private theorem checkNodeLocked_of_parts {L : Linkset} (hp : LockedParts L)
    {i : Nat} {n : LinkNode} (hg : L.nodes.get? i = some n) :
    checkNodeLocked L i n = true := by
  have h := IdxTree.allIdx_sound hp.nodesWs hp.nodesOk hg
  simpa using h

private theorem checkEdgeLocked_of_parts {L : Linkset} (hp : LockedParts L)
    {eIdx : Nat} {e : LinkEdge} (hg : L.edges.get? eIdx = some e) :
    checkEdgeLocked L eIdx e = true := by
  have h := IdxTree.allIdx_sound hp.edgesWs hp.edgesOk hg
  simpa using h

private theorem node_stack_bounds {L : Linkset} (hp : LockedParts L)
    {i : Nat} {n : LinkNode} (hg : L.nodes.get? i = some n) :
    n.liveStackBytes ≤ n.peakStackWitness ∧ n.peakStackWitness ≤ n.maxStackBytes := by
  have hn := checkNodeLocked_of_parts hp hg
  simp only [checkNodeLocked, Bool.and_eq_true, decide_eq_true_eq] at hn
  exact hn.1.1.2

private theorem node_sites_sorted {L : Linkset} (hp : LockedParts L)
    {i : Nat} {n : LinkNode} (hg : L.nodes.get? i = some n) :
    sitesStrictlySorted n.calleeAssumptions = true := by
  have hn := checkNodeLocked_of_parts hp hg
  simp only [checkNodeLocked, Bool.and_eq_true] at hn
  exact hn.1.2.1

private theorem node_site_has_edge {L : Linkset} (hp : LockedParts L)
    {i : Nat} {n : LinkNode} (hg : L.nodes.get? i = some n)
    {sid : SiteId} {assumed : AssumedAbi} (hmem : (sid, assumed) ∈ n.calleeAssumptions) :
    ∃ eIdx e, L.edges.get? eIdx = some e ∧ e.callerIdx = i ∧ e.siteId = sid := by
  have hn := checkNodeLocked_of_parts hp hg
  simp only [checkNodeLocked, Bool.and_eq_true] at hn
  exact (checkNodeSites_sound hn.1.2.2 sid assumed hmem).1

private theorem edge_properties {L : Linkset} (hp : LockedParts L)
    {eIdx : Nat} {e : LinkEdge} (he : L.edges.get? eIdx = some e)
    {nu nv : LinkNode} (hu : L.nodes.get? e.callerIdx = some nu)
    (hv : L.nodes.get? e.calleeIdx = some nv)
    {assumed : AssumedAbi} (hmem : (e.siteId, assumed) ∈ nu.calleeAssumptions) :
    nv.contractId = assumed.expectedContractId ∧
    abiSubsumes nv assumed = true ∧
    listSubsetStr assumed.caps nu.caps = true ∧
    nv.rank < nu.rank ∧
    assumed.callerLiveStack + assumed.callOverhead + nv.peakStackWitness ≤ nu.peakStackWitness := by
  have hchk := checkEdgeLocked_of_parts hp he
  have hss := node_sites_sorted hp hu
  have hlk := lookupSite_of_mem_sorted hss hmem
  simp only [checkEdgeLocked, hu, hv, hlk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hc, _⟩, habi⟩, hcaps⟩, hrank⟩, _⟩, hstack⟩
  exact ⟨hc, habi, hcaps, hrank, hstack⟩

private theorem edge_callee_exists {L : Linkset} (hp : LockedParts L)
    {eIdx : Nat} {e : LinkEdge} (he : L.edges.get? eIdx = some e) :
    ∃ nu nv, L.nodes.get? e.callerIdx = some nu ∧ L.nodes.get? e.calleeIdx = some nv := by
  have hchk := checkEdgeLocked_of_parts hp he
  simp only [checkEdgeLocked] at hchk
  cases hu : L.nodes.get? e.callerIdx with
  | none => simp [hu] at hchk
  | some nu =>
    cases hv : L.nodes.get? e.calleeIdx with
    | none => simp [hu, hv] at hchk
    | some nv => exact ⟨nu, nv, rfl, rfl⟩

private theorem all_nodes_satisfy_by_rank (ContractOK : LinkNode → Prop)
    {L : Linkset} (hp : LockedParts L)
    (hcerts : ∀ i n, L.nodes.get? i = some n → CertHolds ContractOK n) :
    ∀ r i n, L.nodes.get? i = some n → n.rank ≤ r → ContractOK n := by
  intro r
  induction r with
  | zero =>
    intro i n hn hrank
    apply hcerts i n hn
    intro ⟨sid, assumed⟩ hmem
    rcases node_site_has_edge hp hn hmem with ⟨eIdx, e, he, hcaller, hsite⟩
    rcases edge_callee_exists hp he with ⟨nu', nv, hu', hv⟩
    rw [hcaller, hn] at hu'
    cases hu'
    have hmem' : (e.siteId, assumed) ∈ n.calleeAssumptions := by rwa [hsite]
    rcases edge_properties hp he (by rwa [hcaller]) hv hmem' with ⟨_, _, _, hlt, _⟩
    omega
  | succ r ih =>
    intro i n hn hrank
    apply hcerts i n hn
    intro ⟨sid, assumed⟩ hmem
    rcases node_site_has_edge hp hn hmem with ⟨eIdx, e, he, hcaller, hsite⟩
    rcases edge_callee_exists hp he with ⟨nu', nv, hu', hv⟩
    rw [hcaller, hn] at hu'
    cases hu'
    have hmem' : (e.siteId, assumed) ∈ n.calleeAssumptions := by rwa [hsite]
    rcases edge_properties hp he (by rwa [hcaller]) hv hmem' with ⟨hcid, habi, _, hlt, _⟩
    have hle : nv.rank ≤ r := by omega
    exact ⟨nv, hcid, habi, ih e.calleeIdx nv hv hle⟩

private theorem dynamicStack_le_peak {L : Linkset} (hp : LockedParts L) :
    ∀ {u b : Nat}, DynamicStack L u b →
      ∀ nu, L.nodes.get? u = some nu → b ≤ nu.peakStackWitness := by
  intro u b hds
  induction hds with
  | self u nu' hu' =>
    intro nu hu
    rw [hu'] at hu; cases hu
    exact (node_stack_bounds hp hu').1
  | call u v nu' nv' e assumed b hu' hv' hed hcaller hcallee hmem _ ih =>
    intro nu hu
    rw [hu'] at hu; cases hu
    rcases hed with ⟨eIdx, he⟩
    have hbu := ih nv' hv'
    have hprops := edge_properties hp he (by rwa [hcaller]) (by rwa [hcallee]) hmem
    have hstack := hprops.2.2.2.2
    omega

private theorem coherent_state_origins_of_parts {L : Linkset} (hp : LockedParts L) :
    CoherentStateOrigins L := by
  intro e1 e2 tok n1 n2 ⟨idx1, he1⟩ ⟨idx2, he2⟩ ht1 ht2 hn1 hn2
  have h1 := checkEdgeLocked_of_parts hp he1
  have h2 := checkEdgeLocked_of_parts hp he2
  rcases edge_callee_exists hp he1 with ⟨u1, v1, hu1, hv1⟩
  rcases edge_callee_exists hp he2 with ⟨u2, v2, hu2, hv2⟩
  rw [hn1] at hv1; cases hv1
  rw [hn2] at hv2; cases hv2
  simp only [checkEdgeLocked, hu1, hn1, ht1] at h1
  simp only [checkEdgeLocked, hu2, hn2, ht2] at h2
  cases hl1 : lookupSite e1.siteId u1.calleeAssumptions with
  | none => simp [hl1] at h1
  | some a1 =>
    cases hl2 : lookupSite e2.siteId u2.calleeAssumptions with
    | none => simp [hl2] at h2
    | some a2 =>
      cases hlk : L.originReprs.lookup tok with
      | none => simp [hl1, hlk] at h1
      | some reqRepr =>
        simp only [hl1, hlk, Bool.and_eq_true, beq_iff_eq] at h1
        simp only [hl2, hlk, Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨reqRepr, h1.1.2, h2.1.2⟩

private theorem delegated_caps_safe_of_parts {L : Linkset} (hp : LockedParts L) :
    DelegatedCapsSafe L := by
  intro e nu nv assumed ⟨eIdx, he⟩ hu hv hmem
  rcases edge_properties hp he hu hv hmem with ⟨_, habi, hcaps, _, _⟩
  simp only [abiSubsumes, Bool.and_eq_true] at habi
  exact ⟨listSubsetStr_iff.mp habi.1.2, listSubsetStr_iff.mp hcaps⟩

private theorem allRxInDistinct_sound {distinct : NatBST Unit} :
    ∀ {pgs : List Nat}, allRxInDistinct distinct pgs = true →
      ∀ pg ∈ pgs, distinct.contains pg = true
  | [], _, _, h => by cases h
  | p :: ps, hall, pg, hmem => by
      simp only [allRxInDistinct, Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hall.1
      · exact allRxInDistinct_sound hall.2 pg htail

/-! ### Exported Flagship Theorems -/

/-- Flagship Theorem 1 (`linkset_check_sound`):
    If `L.check policy = true` and every node in `L` carries its own modular `CertHolds`
    (never unfolding callee instruction traces!), then:
      1. `RootSatisfies ContractOK L`
      2. `StackSafe L` (nested calls add, sequential siblings take max, peak ≤ root.maxStackBytes)
      3. `CoherentStateOrigins L` (shared state tokens agree on exact `reprId`)
      4. `DelegatedCapsSafe L` (per-edge delegated authority, never unioned across arms). -/
theorem linkset_check_sound (ContractOK : LinkNode → Prop)
    (L : Linkset) (policy : AdmitPolicy)
    (hcheck : L.check policy = true)
    (hcerts : ∀ i n, L.nodes.get? i = some n → CertHolds ContractOK n) :
    RootSatisfies ContractOK L ∧
    StackSafe L ∧
    CoherentStateOrigins L ∧
    DelegatedCapsSafe L := by
  simp only [Linkset.check, Bool.and_eq_true] at hcheck
  have hp := unpack_checkLocked hcheck.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hr : L.nodes.get? L.rootIdx with
    | none =>
      have := hp.rootSome
      simp [hr] at this
    | some rootNode =>
      exact ⟨rootNode, hr, all_nodes_satisfy_by_rank ContractOK hp hcerts rootNode.rank L.rootIdx rootNode hr (Nat.le_refl _)⟩
  · intro rootNode hroot b hds
    have hle1 := dynamicStack_le_peak hp hds rootNode hroot
    have hle2 := (node_stack_bounds hp hroot).2
    omega
  · exact coherent_state_origins_of_parts hp
  · exact delegated_caps_safe_of_parts hp

/-- Companion Theorem: every node in a checked linkset is reachable from `L.rootIdx` (C1). -/
theorem linkset_check_all_reachable (L : Linkset) (policy : AdmitPolicy)
    (hcheck : L.check policy = true) :
    AllReachable L := by
  simp only [Linkset.check, Bool.and_eq_true] at hcheck
  have hp := unpack_checkLocked hcheck.1
  have hbyDepth : ∀ d i n, L.nodes.get? i = some n → n.reachDepth = d → Reachable L i := by
    intro d
    induction d with
    | zero =>
      intro i n hn hd
      have hchk := checkNodeLocked_of_parts hp hn
      simp only [checkNodeLocked, Bool.and_eq_true] at hchk
      have hreach := hchk.1.1.1
      by_cases hroot : i == L.rootIdx
      · have : i = L.rootIdx := beq_iff_eq.mp hroot
        subst this
        exact Reachable.root
      · rw [ite_eq_right hroot] at hreach
        cases hpe : n.reachParentEdge with
        | none => simp [hpe] at hreach
        | some peIdx =>
          simp only [hpe] at hreach
          cases hge : L.edges.get? peIdx with
          | none => simp [hge] at hreach
          | some pe =>
            simp only [hge] at hreach
            by_cases hcal : pe.calleeIdx == i
            · rw [ite_eq_left hcal] at hreach
              cases hpar : L.nodes.get? pe.callerIdx with
              | none => simp [hpar] at hreach
              | some parent =>
                simp only [hpar, beq_iff_eq] at hreach
                omega
            · rw [ite_eq_right hcal] at hreach
              cases hreach
    | succ d ih =>
      intro i n hn hd
      have hchk := checkNodeLocked_of_parts hp hn
      simp only [checkNodeLocked, Bool.and_eq_true] at hchk
      have hreach := hchk.1.1.1
      by_cases hroot : i == L.rootIdx
      · rw [ite_eq_left hroot] at hreach
        simp only [Bool.and_eq_true, beq_iff_eq] at hreach
        omega
      · rw [ite_eq_right hroot] at hreach
        cases hpe : n.reachParentEdge with
        | none => simp [hpe] at hreach
        | some peIdx =>
          simp only [hpe] at hreach
          cases hge : L.edges.get? peIdx with
          | none => simp [hge] at hreach
          | some pe =>
            simp only [hge] at hreach
            by_cases hcal : pe.calleeIdx == i
            · rw [ite_eq_left hcal] at hreach
              cases hpar : L.nodes.get? pe.callerIdx with
              | none => simp [hpar] at hreach
              | some parent =>
                simp only [hpar, beq_iff_eq] at hreach
                have hpd : parent.reachDepth = d := by omega
                have hrParent := ih pe.callerIdx parent hpar hpd
                exact Reachable.step pe.callerIdx i pe hrParent ⟨peIdx, hge⟩ rfl (beq_iff_eq.mp hcal)
            · rw [ite_eq_right hcal] at hreach
              cases hreach
  intro i n hn
  exact hbyDepth n.reachDepth i n hn rfl

/-- Companion Theorem: every node in a checked linkset is admitted by `policy` (C5). -/
theorem linkset_check_admitted (L : Linkset) (policy : AdmitPolicy)
    (hcheck : L.check policy = true) :
    AllAdmitted L policy := by
  simp only [Linkset.check, Linkset.authorizeNow, Bool.and_eq_true] at hcheck
  have hp := unpack_checkLocked hcheck.1
  intro i n hn
  exact IdxTree.allIdx_sound hp.nodesWs hcheck.2 hn

/-- Companion Theorem: every checked linkset satisfies distinct-RX, heap, and instance budgets (C6). -/
theorem linkset_check_resources_bounded (L : Linkset) (policy : AdmitPolicy)
    (hcheck : L.check policy = true) :
    ResourcesBounded L := by
  simp only [Linkset.check, Bool.and_eq_true] at hcheck
  have hp := unpack_checkLocked hcheck.1
  refine ⟨hp.rxBudget, hp.heapBudget, hp.maxInst, ?_⟩
  intro i n hn pg hpg
  have hchk := checkNodeLocked_of_parts hp hn
  simp only [checkNodeLocked, Bool.and_eq_true] at hchk
  exact allRxInDistinct_sound hchk.2.2 pg hpg

/-- Companion Theorem: every edge in a checked linkset connects caller & callee on the exact
    same target execution fabric (rejects cross-fabric calls even if site declares callee fabric). -/
theorem linkset_check_same_fabric (L : Linkset) (policy : AdmitPolicy)
    (hcheck : L.check policy = true) :
    SameFabricEdges L := by
  simp only [Linkset.check, Bool.and_eq_true] at hcheck
  have hp := unpack_checkLocked hcheck.1
  intro e nu nv ⟨eIdx, he⟩ hu hv
  have hchk := checkEdgeLocked_of_parts hp he
  simp only [checkEdgeLocked, hu, hv] at hchk
  cases hlk : lookupSite e.siteId nu.calleeAssumptions with
  | none => simp [hlk] at hchk
  | some assumed =>
    simp only [hlk, Bool.and_eq_true] at hchk
    exact TargetFabric.beq_eq hchk.1.1.1.1.1.2

/-! ### Flagship Theorem 2: Zero-Reproof Leaf Swap (`swap_leaf_preserves_check`) -/

/-- Replace node at `idx` in `L` with `n'`. -/
def Linkset.replaceNode (L : Linkset) (idx : Nat) (n' : LinkNode) : Linkset :=
  { L with nodes := L.nodes.setAt idx n' }

/-- Preconditions for a valid leaf-only replacement `n ↦ n'` at index `idx` under `policy`. -/
structure ValidLeafSwap (L : Linkset) (policy : AdmitPolicy) (idx : Nat)
    (n n' : LinkNode) : Prop where
  atIdx : L.nodes.get? idx = some n
  oldLeaf : n.calleeAssumptions = []
  newLeaf : n'.calleeAssumptions = []
  sameKey : n'.nodeKey = n.nodeKey
  sameContract : n'.contractId = n.contractId
  subsumes : nodeAbiSubsumes n' n = true
  sameRepr : n'.reprId = n.reprId
  sameRank : n'.rank = n.rank
  sameReachDepth : n'.reachDepth = n.reachDepth
  sameReachParent : n'.reachParentEdge = n.reachParentEdge
  sameEdgeStart : n'.edgeStart = n.edgeStart
  peakGeLive : n'.liveStackBytes ≤ n'.peakStackWitness
  peakLeOld : n'.peakStackWitness ≤ n.peakStackWitness
  peakLeMax : n'.peakStackWitness ≤ n'.maxStackBytes
  arenaLe : n'.arenaBytes ≤ n.arenaBytes
  rxSorted : listStrictlySortedNat n'.rxPages = true
  rxInDistinct : allRxInDistinct L.distinctRxPages n'.rxPages = true
  admitted : policyAdmitsNode policy n' = true

/-- Flagship Theorem 2 (`swap_leaf_preserves_check`):
    Replacing a leaf `n` with `n'` where `abi(n') ⊑ abi(n)` (preserving `reprId`, fitting
    policy/RX/heap/stack) preserves `L'.check policy = true` AND, given ONLY the original
    nodes' `CertHolds` plus `CertHolds ContractOK n'` (ZERO caller re-proving!), establishes
    `RootSatisfies ∧ StackSafe ∧ CoherentStateOrigins ∧ DelegatedCapsSafe` on the swapped linkset! -/
theorem swap_leaf_preserves_check (ContractOK : LinkNode → Prop)
    (L : Linkset) (policy : AdmitPolicy) (idx : Nat) (n n' : LinkNode)
    (hcheck : L.check policy = true)
    (hswap : ValidLeafSwap L policy idx n n')
    (hcerts : ∀ i m, L.nodes.get? i = some m → CertHolds ContractOK m)
    (hcertNew : CertHolds ContractOK n') :
    (L.replaceNode idx n').check policy = true ∧
    (RootSatisfies ContractOK (L.replaceNode idx n') ∧
     StackSafe (L.replaceNode idx n') ∧
     CoherentStateOrigins (L.replaceNode idx n') ∧
     DelegatedCapsSafe (L.replaceNode idx n')) := by
  simp only [Linkset.check, Bool.and_eq_true] at hcheck
  have hp := unpack_checkLocked hcheck.1
  let L' := L.replaceNode idx n'
  have hcheck' : L'.check policy = true := by
    simp only [Linkset.check, Linkset.checkLocked, Linkset.authorizeNow,
      L', Linkset.replaceNode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    have hws' : (L.nodes.setAt idx n').wellSized = true := IdxTree.setAt_wellSized hp.nodesWs
    have hsorted' := IdxTree.setAt_checkStrictlySorted_keyEq (fun x => x.nodeKey)
      hswap.atIdx hswap.sameKey hp.nodesSorted
    have hroot' : ((L.nodes.setAt idx n').get? L.rootIdx).isSome = true := by
      by_cases hri : idx = L.rootIdx
      · subst hri
        rw [IdxTree.setAt_get?_same hp.nodesWs hswap.atIdx]; rfl
      · rw [IdxTree.setAt_get?_ne hri]; exact hp.rootSome
    have hedgeCnt' : L.edges.size = (L.nodes.setAt idx n').sumNat (fun m => m.calleeAssumptions.length) := by
      have hlenEq : n'.calleeAssumptions.length = n.calleeAssumptions.length := by
        simp [hswap.oldLeaf, hswap.newLeaf]
      rw [IdxTree.setAt_sumNat_eq (fun m => m.calleeAssumptions.length) hswap.atIdx hlenEq]
      exact hp.edgeCount
    have hheap' : (L.nodes.setAt idx n').sumNat (fun m => m.arenaBytes) ≤ L.heapBudget := by
      have hle := IdxTree.setAt_sumNat_le (fun m => m.arenaBytes) hswap.atIdx hswap.arenaLe
      have hhb := hp.heapBudget
      omega
    have hinst' : (L.nodes.setAt idx n').size ≤ L.maxInstances := by
      rw [IdxTree.setAt_size]; exact hp.maxInst
    have hnodes' : (L.nodes.setAt idx n').allIdx (checkNodeLocked L') 0 = true := by
      refine IdxTree.setAt_allIdx_ext hp.nodesWs hp.nodesOk ?_ ?_
      · intro i m hgm hne hchkM
        simp only [Nat.zero_add] at hchkM ⊢
        simp only [checkNodeLocked, L', Linkset.replaceNode, Bool.and_eq_true] at hchkM ⊢
        refine ⟨⟨⟨?_, hchkM.1.1.2⟩, hchkM.1.2⟩, hchkM.2⟩
        have hreach := hchkM.1.1.1
        by_cases hri : i = L.rootIdx
        · simp only [hri, beq_self_eq_true, ↓reduceIte] at hreach ⊢
          exact hreach
        · have hneB : (i == L.rootIdx) = false := beq_false_of_ne hri
          simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hreach ⊢
          cases hpe : m.reachParentEdge with
          | none => simp [hpe] at hreach
          | some peIdx =>
            simp only [hpe] at hreach ⊢
            cases hge : L.edges.get? peIdx with
            | none => simp [hge] at hreach
            | some pe =>
              simp only [hge] at hreach ⊢
              by_cases hcal : pe.calleeIdx = i
              · simp only [hcal, beq_self_eq_true, ↓reduceIte] at hreach ⊢
                by_cases hpi : idx = pe.callerIdx
                · subst hpi
                  rw [hswap.atIdx] at hreach
                  rw [IdxTree.setAt_get?_same hp.nodesWs hswap.atIdx]
                  dsimp only at hreach ⊢
                  rw [hswap.sameReachDepth]
                  exact hreach
                · rw [IdxTree.setAt_get?_ne hpi]
                  exact hreach
              · have hcalB : (pe.calleeIdx == i) = false := beq_false_of_ne hcal
                simp [hcalB] at hreach
      · -- checkNodeLocked L' idx n'
        simp only [Nat.zero_add, checkNodeLocked, L', Linkset.replaceNode, Bool.and_eq_true]
        have hchkOld := checkNodeLocked_of_parts hp hswap.atIdx
        simp only [checkNodeLocked, Bool.and_eq_true] at hchkOld
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · have hreach := hchkOld.1.1.1
          rw [hswap.sameReachDepth, hswap.sameReachParent]
          by_cases hri : idx = L.rootIdx
          · simp only [hri, beq_self_eq_true, ↓reduceIte] at hreach ⊢
            exact hreach
          · have hneB : (idx == L.rootIdx) = false := beq_false_of_ne hri
            simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hreach ⊢
            cases hpe : n.reachParentEdge with
            | none => simp [hpe] at hreach
            | some peIdx =>
              simp only [hpe] at hreach ⊢
              cases hge : L.edges.get? peIdx with
              | none => simp [hge] at hreach
              | some pe =>
                simp only [hge] at hreach ⊢
                by_cases hcal : pe.calleeIdx = idx
                · simp only [hcal, beq_self_eq_true, ↓reduceIte] at hreach ⊢
                  by_cases hpi : idx = pe.callerIdx
                  · subst hpi
                    rw [hswap.atIdx] at hreach
                    rw [IdxTree.setAt_get?_same hp.nodesWs hswap.atIdx]
                    dsimp only at hreach ⊢
                    rw [hswap.sameReachDepth]
                    exact hreach
                  · rw [IdxTree.setAt_get?_ne hpi]
                    exact hreach
                · have hcalB : (pe.calleeIdx == idx) = false := beq_false_of_ne hcal
                  simp [hcalB] at hreach
        · simp only [decide_eq_true_eq]
          exact ⟨hswap.peakGeLive, hswap.peakLeMax⟩
        · simp [hswap.newLeaf, sitesStrictlySorted, checkNodeSites]
        · exact ⟨hswap.rxSorted, hswap.rxInDistinct⟩
    have hedges' : L.edges.allIdx (checkEdgeLocked L') 0 = true := by
      have hmap : ∀ {et : IdxTree LinkEdge} {eb : Nat},
          et.wellSized = true → et.allIdx (checkEdgeLocked L) eb = true →
          (∀ j e, et.get? j = some e → checkEdgeLocked L (eb + j) e = true →
            checkEdgeLocked L' (eb + j) e = true) →
          et.allIdx (checkEdgeLocked L') eb = true := by
        intro et
        induction et with
        | empty => intros; rfl
        | leaf e =>
          intro eb _ h1 h2
          simpa [IdxTree.allIdx] using h2 0 e rfl (by simpa [IdxTree.allIdx] using h1)
        | branch elc etc el er ihl ihr =>
          intro eb hews h1 h2
          simp only [IdxTree.wellSized, Bool.and_eq_true, beq_iff_eq] at hews
          rcases hews with ⟨⟨⟨helc, _⟩, hewl⟩, hewr⟩
          simp only [IdxTree.allIdx, Bool.and_eq_true] at h1 ⊢
          refine ⟨ihl hewl h1.1 ?_, ihr hewr h1.2 ?_⟩
          · intro j e hgj hcj
            have hj : j < elc := helc ▸ IdxTree.get?_lt_size hewl hgj
            exact h2 j e (by simp [IdxTree.get?, ite_eq_left hj, hgj]) hcj
          · intro j e hgj hcj
            have hgt : ¬ (elc + j < elc) := by omega
            have hsub : elc + j - elc = j := by omega
            have heq : eb + (elc + j) = eb + elc + j := by omega
            rw [← heq]
            exact h2 (elc + j) e (by simp [IdxTree.get?, ite_eq_right hgt, hsub, hgj]) (by rwa [heq])
      refine hmap hp.edgesWs hp.edgesOk ?_
      intro j e hge hce
      simp only [Nat.zero_add] at hce ⊢
      -- `idx` is a leaf (calleeAssumptions = []), so e.callerIdx ≠ idx!
      have hcallerNe : idx ≠ e.callerIdx := by
        intro heq
        subst heq
        simp only [checkEdgeLocked, hswap.atIdx] at hce
        cases hv : L.nodes.get? e.calleeIdx with
        | none => simp [hv] at hce
        | some _ => simp [hv, hswap.oldLeaf, lookupSite] at hce
      simp only [checkEdgeLocked, L', Linkset.replaceNode] at hce ⊢
      rw [IdxTree.setAt_get?_ne hcallerNe]
      by_cases hcalleeEq : idx = e.calleeIdx
      · subst hcalleeEq
        rw [hswap.atIdx] at hce
        rw [IdxTree.setAt_get?_same hp.nodesWs hswap.atIdx]
        cases hu : L.nodes.get? e.callerIdx with
        | none => simp [hu] at hce
        | some caller =>
          simp only [hu] at hce ⊢
          cases hlk : lookupSite e.siteId caller.calleeAssumptions with
          | none => simp [hlk] at hce
          | some assumed =>
            simp only [hlk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hce ⊢
            rcases hce with ⟨⟨⟨⟨⟨⟨hcid, hfab⟩, habi⟩, hcaps⟩, hrank⟩, hc4⟩, hstk⟩
            have hsubFab : (n'.targetFabric == n.targetFabric) = true := by
              have hs := hswap.subsumes
              simp only [nodeAbiSubsumes, Bool.and_eq_true] at hs
              exact hs.1.1.1.1.1
            have hfabEq : n.targetFabric = n'.targetFabric :=
              (TargetFabric.beq_eq hsubFab).symm
            refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hcaps⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [hswap.sameContract]; exact hcid
            · rw [← hfabEq]; exact hfab
            · exact nodeAbiSubsumes_trans_assumed hswap.subsumes habi
            · rw [hswap.sameRank]; exact hrank
            · rw [hswap.sameRepr]; exact hc4
            · have := hswap.peakLeOld; omega
      · rw [IdxTree.setAt_get?_ne hcalleeEq]
        exact hce
    have hauth' : (L.nodes.setAt idx n').allIdx (fun _ m => policyAdmitsNode policy m) 0 = true :=
      IdxTree.setAt_allIdx hcheck.2 hswap.admitted
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hws', hp.edgesWs⟩, hsorted'⟩, hp.edgesSorted⟩, hp.rxWs⟩, hp.rxSorted⟩,
      hp.origWs⟩, hp.origSorted⟩, hroot'⟩, hedgeCnt'⟩, hnodes'⟩, hedges'⟩,
      ⟨⟨hp.rxBudget, hheap'⟩, hinst'⟩⟩, hauth'⟩
  refine ⟨hcheck', linkset_check_sound ContractOK L' policy hcheck' ?_⟩
  intro i m hgm
  by_cases hi : idx = i
  · subst hi
    have hsame : (L.nodes.setAt idx n').get? idx = some n' :=
      IdxTree.setAt_get?_same hp.nodesWs hswap.atIdx
    simp only [L', Linkset.replaceNode, hsame] at hgm
    cases hgm
    exact hcertNew
  · simp only [L', Linkset.replaceNode, IdxTree.setAt_get?_ne hi] at hgm
    exact hcerts i m hgm

/-! ## Section 5: Concrete Accepting Witnesses & ALL 15 Fail-Closed Negative Controls -/

def defaultPolicy : AdmitPolicy :=
  { allowedTiers := [.t1NativeBytes]
  , bannedCheckers := ["legacy-broken-checker-v0"]
  , revokedImpls := ["impl_revoked_000"]
  , isaProfile := ["sse42", "avx2"]
  }

/-! ### Positive Witness 1: Shared-State Diamond (`shared_state_diamond_accepted`)
    Root calls `insert_arm` and `get_arm`, both carrying `StateOrigin = 1` and calling
    shared leaf `table_leaf` (sharing RX page `10` so distinct RX pages = 3 < naive sum 4!).
    Nested calls sum stack (`root 32 + 16 + insert(48 + 16 + leaf 32) = 144 ≤ 160`);
    sequential siblings (`insert` peak 96, `get` peak 80) take `max` (`96`). -/

private def diamLeaf : LinkNode :=
  { nodeKey := 10
  , implId := "impl_kv_leaf_avx2"
  , contractId := "ctr_kv_slot"
  , abiId := "abi_kv_slot_avx2"
  , targetFabric := .x86_64
  , tier := .t1NativeBytes
  , isaRequired := ["avx2"]
  , checkerId := "noble-pcc-lean435-v1"
  , maxStackBytes := 64
  , liveStackBytes := 32
  , peakStackWitness := 32
  , clobbers := ["r10"]
  , stepGrade := some 32
  , caps := ["Net"]
  , oomSuccessRegion := 1024
  , reprId := some "noble-repr/v1:kv_soa_fnv1a"
  , rxPages := [10]
  , arenaBytes := 4096
  , rank := 0
  , reachDepth := 2
  , reachParentEdge := some 2
  , edgeStart := 0
  , calleeAssumptions := []
  }

private def diamInsert : LinkNode :=
  { nodeKey := 20
  , implId := "impl_kv_insert_avx2"
  , contractId := "ctr_kv_insert"
  , abiId := "abi_kv_insert_avx2"
  , targetFabric := .x86_64
  , tier := .t1NativeBytes
  , isaRequired := ["avx2"]
  , checkerId := "noble-pcc-lean435-v1"
  , maxStackBytes := 112
  , liveStackBytes := 48
  , peakStackWitness := 96
  , clobbers := ["r10"]
  , stepGrade := some 96
  , caps := ["Net"]
  , oomSuccessRegion := 1024
  , reprId := some "noble-repr/v1:kv_soa_fnv1a"
  , rxPages := [10, 11]
  , arenaBytes := 1024
  , rank := 1
  , reachDepth := 1
  , reachParentEdge := some 0
  , edgeStart := 2
  , calleeAssumptions :=
      [ (0, { expectedContractId := "ctr_kv_slot"
            , targetFabric := .x86_64
            , maxStackBytes := 64
            , allowedClobbers := ["r10", "r11"]
            , stepGrade := some 64
            , caps := ["Net"]
            , oomSuccessRegion := 512
            , callerLiveStack := 48
            , callOverhead := 16 })
      ]
  }

private def diamGet : LinkNode :=
  { nodeKey := 30
  , implId := "impl_kv_get_avx2"
  , contractId := "ctr_kv_get"
  , abiId := "abi_kv_get_avx2"
  , targetFabric := .x86_64
  , tier := .t1NativeBytes
  , isaRequired := ["avx2"]
  , checkerId := "noble-pcc-lean435-v1"
  , maxStackBytes := 96
  , liveStackBytes := 32
  , peakStackWitness := 80
  , clobbers := ["r10"]
  , stepGrade := some 80
  , caps := ["Net"]
  , oomSuccessRegion := 1024
  , reprId := some "noble-repr/v1:kv_soa_fnv1a"
  , rxPages := [11]
  , arenaBytes := 512
  , rank := 1
  , reachDepth := 1
  , reachParentEdge := some 1
  , edgeStart := 3
  , calleeAssumptions :=
      [ (0, { expectedContractId := "ctr_kv_slot"
            , targetFabric := .x86_64
            , maxStackBytes := 64
            , allowedClobbers := ["r10"]
            , stepGrade := some 64
            , caps := ["Net"]
            , oomSuccessRegion := 512
            , callerLiveStack := 32
            , callOverhead := 16 })
      ]
  }

private def diamRoot : LinkNode :=
  { nodeKey := 40
  , implId := "impl_kv_root_avx2"
  , contractId := "ctr_kv_service"
  , abiId := "abi_kv_service_avx2"
  , targetFabric := .x86_64
  , tier := .t1NativeBytes
  , isaRequired := ["avx2"]
  , checkerId := "noble-pcc-lean435-v1"
  , maxStackBytes := 160
  , liveStackBytes := 32
  , peakStackWitness := 144
  , clobbers := ["r10"]
  , stepGrade := some 256
  , caps := ["Net"]
  , oomSuccessRegion := 1024
  , reprId := none
  , rxPages := [12]
  , arenaBytes := 256
  , rank := 2
  , reachDepth := 0
  , reachParentEdge := none
  , edgeStart := 0
  , calleeAssumptions :=
      [ (0, { expectedContractId := "ctr_kv_insert"
            , targetFabric := .x86_64
            , maxStackBytes := 112
            , allowedClobbers := ["r10"]
            , stepGrade := some 128
            , caps := ["Net"]
            , oomSuccessRegion := 512
            , callerLiveStack := 32
            , callOverhead := 16 })
      , (1, { expectedContractId := "ctr_kv_get"
            , targetFabric := .x86_64
            , maxStackBytes := 96
            , allowedClobbers := ["r10"]
            , stepGrade := some 128
            , caps := ["Net"]
            , oomSuccessRegion := 512
            , callerLiveStack := 32
            , callOverhead := 16 })
      ]
  }

-- Canonical edge ordering: sorted by (callerIdx, siteId).
-- Node indices: 0 = diamLeaf, 1 = diamInsert, 2 = diamGet, 3 = diamRoot.
-- Wait: edges for caller 1 at idx 0, caller 2 at idx 1, caller 3 at idx 2,3!
private def diamLeaf' : LinkNode := { diamLeaf with reachParentEdge := some 0, edgeStart := 0 }
private def diamInsert' : LinkNode := { diamInsert with reachParentEdge := some 2, edgeStart := 0 }
private def diamGet' : LinkNode := { diamGet with reachParentEdge := some 3, edgeStart := 1 }
private def diamRoot' : LinkNode := { diamRoot with reachParentEdge := none, edgeStart := 2 }

def sharedStateDiamondLinkset : Linkset :=
  { rootIdx := 3
  , nodes := IdxTree.ofList [diamLeaf', diamInsert', diamGet', diamRoot']
  , edges := IdxTree.ofList
      [ { callerIdx := 1, siteId := 0, calleeIdx := 0, stateToken := some 1 }
      , { callerIdx := 2, siteId := 0, calleeIdx := 0, stateToken := some 1 }
      , { callerIdx := 3, siteId := 0, calleeIdx := 1, stateToken := some 1 }
      , { callerIdx := 3, siteId := 1, calleeIdx := 2, stateToken := some 1 }
      ]
  , distinctRxPages := NatBST.ofSortedNats [10, 11, 12]
  , originReprs := NatBST.ofSortedList [(1, "noble-repr/v1:kv_soa_fnv1a")]
  , rxPageBudget := 3
  , heapBudget := 8192
  , maxInstances := 8
  }

theorem shared_state_diamond_accepted :
    sharedStateDiamondLinkset.check defaultPolicy = true := rfl

theorem shared_state_diamond_sound (ContractOK : LinkNode → Prop)
    (hcerts : ∀ i n, sharedStateDiamondLinkset.nodes.get? i = some n → CertHolds ContractOK n) :
    RootSatisfies ContractOK sharedStateDiamondLinkset ∧
    StackSafe sharedStateDiamondLinkset ∧
    CoherentStateOrigins sharedStateDiamondLinkset ∧
    DelegatedCapsSafe sharedStateDiamondLinkset :=
  linkset_check_sound ContractOK sharedStateDiamondLinkset defaultPolicy
    shared_state_diamond_accepted hcerts

/-! ### Concrete Leaf Swap Witness (`leaf_swap_concrete_accepted`) -/

private def diamLeafSwapped : LinkNode :=
  { diamLeaf' with
      implId := "impl_kv_leaf_fast_bitmask"
    , abiId := "abi_kv_slot_bitmask"
    , maxStackBytes := 48
    , liveStackBytes := 24
    , peakStackWitness := 24
    , clobbers := []
    , stepGrade := some 24
    , oomSuccessRegion := 2048
    , arenaBytes := 2048
  }

theorem leaf_swap_concrete_accepted :
    (sharedStateDiamondLinkset.replaceNode 0 diamLeafSwapped).check defaultPolicy = true := rfl

/-! ### Positive Witness 2: Two Independent State Origins (`independent_origins_accepted`)
    StateOrigin 1 uses `noble-repr/v1:kv_avx2_fnv1a`;
    StateOrigin 2 uses `noble-repr/v1:kv_compact_siphash`!
    Because the two origins are independent, different `reprId`s are cleanly accepted! -/

private def indepOrigin1Node : LinkNode :=
  { diamLeaf' with
      nodeKey := 10
    , implId := "impl_store_a_fnv1a"
    , contractId := "ctr_store_a"
    , reprId := some "noble-repr/v1:kv_avx2_fnv1a"
    , rank := 0
    , reachDepth := 1
    , reachParentEdge := some 0
    , edgeStart := 0
    , rxPages := [20]
  }

private def indepOrigin2Node : LinkNode :=
  { diamLeaf' with
      nodeKey := 20
    , implId := "impl_store_b_siphash"
    , contractId := "ctr_store_b"
    , reprId := some "noble-repr/v1:kv_compact_siphash"
    , rank := 0
    , reachDepth := 1
    , reachParentEdge := some 1
    , edgeStart := 0
    , rxPages := [21]
  }

private def indepRootNode : LinkNode :=
  { diamRoot' with
      nodeKey := 30
    , implId := "impl_dual_store_root"
    , contractId := "ctr_dual_store"
    , rank := 1
    , reachDepth := 0
    , reachParentEdge := none
    , edgeStart := 0
    , rxPages := [22]
    , calleeAssumptions :=
        [ (0, { expectedContractId := "ctr_store_a"
              , targetFabric := .x86_64
              , maxStackBytes := 64
              , allowedClobbers := ["r10"]
              , stepGrade := some 64
              , caps := ["Net"]
              , oomSuccessRegion := 512
              , callerLiveStack := 32
              , callOverhead := 16 })
        , (1, { expectedContractId := "ctr_store_b"
              , targetFabric := .x86_64
              , maxStackBytes := 64
              , allowedClobbers := ["r10"]
              , stepGrade := some 64
              , caps := ["Net"]
              , oomSuccessRegion := 512
              , callerLiveStack := 32
              , callOverhead := 16 })
        ]
  }

def independentOriginsLinkset : Linkset :=
  { rootIdx := 2
  , nodes := IdxTree.ofList [indepOrigin1Node, indepOrigin2Node, indepRootNode]
  , edges := IdxTree.ofList
      [ { callerIdx := 2, siteId := 0, calleeIdx := 0, stateToken := some 1 }
      , { callerIdx := 2, siteId := 1, calleeIdx := 1, stateToken := some 2 }
      ]
  , distinctRxPages := NatBST.ofSortedNats [20, 21, 22]
  , originReprs := NatBST.ofSortedList
      [ (1, "noble-repr/v1:kv_avx2_fnv1a")
      , (2, "noble-repr/v1:kv_compact_siphash")
      ]
  , rxPageBudget := 3
  , heapBudget := 16384
  , maxInstances := 4
  }

theorem independent_origins_accepted :
    independentOriginsLinkset.check defaultPolicy = true := rfl

/-! ### ALL 15 Fail-Closed Negative Controls (each proved `= false` by `rfl`!) -/

-- 1. Mutually-assuming X/Y cycle (`neg_xy_cycle`) -> fails C3 (rank(callee) < rank(caller))
private def cycleNodeX : LinkNode :=
  { diamInsert' with
      nodeKey := 10, implId := "impl_x", contractId := "ctr_x", rank := 1
    , reachDepth := 0, reachParentEdge := none, edgeStart := 0
    , maxStackBytes := 256, peakStackWitness := 128
    , calleeAssumptions :=
        [ (0, { expectedContractId := "ctr_y", targetFabric := .x86_64
              , maxStackBytes := 256, allowedClobbers := ["r10"], stepGrade := some 128
              , caps := ["Net"], oomSuccessRegion := 512, callerLiveStack := 16, callOverhead := 8 }) ]
  }

private def cycleNodeY : LinkNode :=
  { diamGet' with
      nodeKey := 20, implId := "impl_y", contractId := "ctr_y", rank := 0
    , reachDepth := 1, reachParentEdge := some 0, edgeStart := 1
    , maxStackBytes := 256, peakStackWitness := 128
    , calleeAssumptions :=
        [ (0, { expectedContractId := "ctr_x", targetFabric := .x86_64
              , maxStackBytes := 256, allowedClobbers := ["r10"], stepGrade := some 128
              , caps := ["Net"], oomSuccessRegion := 512, callerLiveStack := 16, callOverhead := 8 }) ]
  }

def negXyCycleLinkset : Linkset :=
  { rootIdx := 0
  , nodes := IdxTree.ofList [cycleNodeX, cycleNodeY]
  , edges := IdxTree.ofList
      [ { callerIdx := 0, siteId := 0, calleeIdx := 1, stateToken := none }
      , { callerIdx := 1, siteId := 0, calleeIdx := 0, stateToken := none }
      ]
  , distinctRxPages := NatBST.ofSortedNats [10, 11]
  , originReprs := .empty
  , rxPageBudget := 4
  , heapBudget := 8192
  , maxInstances := 4
  }

theorem neg_xy_cycle : negXyCycleLinkset.check defaultPolicy = false := rfl

-- 2. `insert` and `get` with different `repr_id` on one state origin (`neg_repr_mismatch`) -> fails C4
def negReprMismatchLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 2
    { diamGet' with reprId := some "noble-repr/v1:kv_aos_fnv1a" }

theorem neg_repr_mismatch : negReprMismatchLinkset.check defaultPolicy = false := rfl

-- 3. Same generic container with two hash `spec_id`s exchanging a handle (`neg_dict_incoherence`) -> fails C4
def negDictIncoherenceLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 2
    { diamGet' with reprId := some "noble-repr/v1:kv_soa_siphash" }

theorem neg_dict_incoherence : negDictIncoherenceLinkset.check defaultPolicy = false := rfl

-- 4. Callee stack = assumed + 8 (`neg_stack_exceeded`) -> fails C2
def negStackExceededLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with maxStackBytes := 72 }

theorem neg_stack_exceeded : negStackExceededLinkset.check defaultPolicy = false := rfl

-- 5. Missing step grade (`none` = ⊤) on guarantee side when required (`neg_absent_step_grade`) -> fails C2
def negAbsentStepGradeLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with stepGrade := none }

theorem neg_absent_step_grade : negAbsentStepGradeLinkset.check defaultPolicy = false := rfl

-- 6. Extra clobbered register (`neg_extra_clobber`) -> fails C2
def negExtraClobberLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with clobbers := ["r10", "r12"] }

theorem neg_extra_clobber : negExtraClobberLinkset.check defaultPolicy = false := rfl

-- 7a. `DMA` needed where only `{Net}` is granted (`neg_cap_leak`) -> fails C2
def negCapLeakLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with caps := ["Net", "DMA"] }

theorem neg_cap_leak : negCapLeakLinkset.check defaultPolicy = false := rfl

-- 7b. `Net` granted only on arm A, invoked via arm B which holds `{}` (`neg_cap_leak_diamond_arm`) -> fails C2 delegated caps
def negCapLeakDiamondArmLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 2
    { diamGet' with caps := [] }

theorem neg_cap_leak_diamond_arm : negCapLeakDiamondArmLinkset.check defaultPolicy = false := rfl

-- 8. `T2` impl under a `T1`-only policy (`neg_tier_disallowed`) -> fails C5
def negTierDisallowedLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with tier := .t2PortableBytecode }

theorem neg_tier_disallowed : negTierDisallowedLinkset.check defaultPolicy = false := rfl

-- 9. Revoked cert (`neg_revoked_cert`) -> fails C5
def negRevokedCertLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with implId := "impl_revoked_000" }

theorem neg_revoked_cert : negRevokedCertLinkset.check defaultPolicy = false := rfl

-- 10. AVX-512 impl on a non-AVX-512 profile (`neg_isa_unsupported`) -> fails C5
def negIsaUnsupportedLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with isaRequired := ["avx512"] }

theorem neg_isa_unsupported : negIsaUnsupportedLinkset.check defaultPolicy = false := rfl

-- 11. Distinct RX pages = budget + 1 (`neg_rx_budget_exceeded`) -> fails C6
def negRxBudgetExceededLinkset : Linkset :=
  { sharedStateDiamondLinkset with
      distinctRxPages := NatBST.ofSortedNats [10, 11, 12, 13]
    , rxPageBudget := 3
  }

theorem neg_rx_budget_exceeded : negRxBudgetExceededLinkset.check defaultPolicy = false := rfl

-- 12. Unreachable extra node (`neg_unreachable_node`) -> fails C1
private def orphanNode : LinkNode :=
  { diamLeaf' with
      nodeKey := 50
    , implId := "impl_orphan_unreachable"
    , reachDepth := 0
    , reachParentEdge := none
    , edgeStart := 4
  }

def negUnreachableNodeLinkset : Linkset :=
  { sharedStateDiamondLinkset with
      nodes := IdxTree.ofList [diamLeaf', diamInsert', diamGet', diamRoot', orphanNode]
  }

theorem neg_unreachable_node : negUnreachableNodeLinkset.check defaultPolicy = false := rfl

-- 13. Permuted / unsorted node order (`neg_unsorted_nodes`) -> fails C7
def negUnsortedNodesLinkset : Linkset :=
  { sharedStateDiamondLinkset with
      nodes := IdxTree.ofList [diamInsert', diamLeaf', diamGet', diamRoot']
  }

theorem neg_unsorted_nodes : negUnsortedNodesLinkset.check defaultPolicy = false := rfl

-- 14. Cross-fabric call `x86_64 → wasm32` (`neg_cross_fabric_call`) -> fails C2
def negCrossFabricCallLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with targetFabric := .wasm32 }

theorem neg_cross_fabric_call : negCrossFabricCallLinkset.check defaultPolicy = false := rfl

-- 14b. Cross-fabric call where caller's site explicitly declares callee's fabric (`x86_64` caller
--      with `assumed.targetFabric = .wasm32` calling `.wasm32` callee) MUST STILL FAIL CLOSED!
private def diamInsertWasmSite : LinkNode :=
  { diamInsert' with
      calleeAssumptions :=
        [ (0, { expectedContractId := "ctr_kv_slot"
              , targetFabric := .wasm32
              , maxStackBytes := 64
              , allowedClobbers := ["r10", "r11"]
              , stepGrade := some 64
              , caps := ["Net"]
              , oomSuccessRegion := 512
              , callerLiveStack := 48
              , callOverhead := 16 })
        ]
  }

private def diamGetWasmSite : LinkNode :=
  { diamGet' with
      calleeAssumptions :=
        [ (0, { expectedContractId := "ctr_kv_slot"
              , targetFabric := .wasm32
              , maxStackBytes := 64
              , allowedClobbers := ["r10"]
              , stepGrade := some 64
              , caps := ["Net"]
              , oomSuccessRegion := 512
              , callerLiveStack := 32
              , callOverhead := 16 })
        ]
  }

def negCrossFabricSiteDeclaredCalleeLinkset : Linkset :=
  let s1 := sharedStateDiamondLinkset.replaceNode 0 { diamLeaf' with targetFabric := .wasm32 }
  let s2 := s1.replaceNode 1 diamInsertWasmSite
  s2.replaceNode 2 diamGetWasmSite

theorem neg_cross_fabric_site_declared_callee :
    negCrossFabricSiteDeclaredCalleeLinkset.check defaultPolicy = false := rfl

-- 15. Banned `checker_id` (`neg_banned_checker`) -> fails C5
def negBannedCheckerLinkset : Linkset :=
  sharedStateDiamondLinkset.replaceNode 0
    { diamLeaf' with checkerId := "legacy-broken-checker-v0" }

theorem neg_banned_checker : negBannedCheckerLinkset.check defaultPolicy = false := rfl

end NobleLinksetSem
