/-!
# Noble Declarative Contracts, Untrusted Hint Sidecars & Micromega Integer-Cut LIA (`NobleHintCutSem`)

Standalone pure Lean 4.35 formalization (`0 sorryAx`, `0` native `bv_decide` axioms —
strictly `["propext", "Classical.choice", "Quot.sound"]`) proving:

1. **Micromega-Style Integer Cut & Case-Split Reflective LIA Checker (`checkIntCutCert`, `checkIntCutCert_sound`)**:
   - Extends pure rational Farkas non-negative linear combinations (`farkas`, `farkasFalse`) with:
     - **Gomory / integer division tightening cut (`divCut`)**: if `k * e ≤ c` with `k > 0`,
       deduces `e ≤ c / k` (`Int.ediv`, e.g. `2*x ≤ 3 ⇒ x ≤ 1`, `2*i ≤ 2*n - 1 ⇒ i ≤ n - 1`),
     - **Parity contradiction cut (`parityCut`)**: `2 * e = 2 * k + 1 ⇒ False`,
     - **Finite integer case-enumeration split (`caseSplit`)**: branches on `e ≤ k ∨ e ≥ k + 1`
       where both branches discharge.
   - Zero `omega` tactics at certificate check time: every concrete certificate discharges by
     pure kernel reduction (`rfl`).
   - Proves **`integer_cut_solves_rational_gap`** (`2*i ≤ 2*n - 1 → i ≤ n - 1` via `divCut`) AND
     **`pure_farkas_cannot_prove_rational_gap`** (proving pure rational Farkas alone cannot close it).

2. **Ghost-Erasure & Zero-Runtime-Overhead (`erase_contracts_and_hints_zero_overhead`, `hint_sidecar_contract_invariant`)**:
   - Strictly separates declarative contracts (`ContractSpec`: `requires`, `ensures`, `grades` —
     ZERO `lemma { ... }` proof-term or tactic syntax!) from untrusted proof-hint sidecars
     (`HintSidecar`: `invariant`, `decreases`, `IntCutCert` witnesses).
   - Proves `eraseHints` & `eraseInstrStream` remove 100% of contract/hint data (**0 extra emitted
     instructions, 0 extra runtime steps**).
   - Proves `contractId` depends ONLY on `(requires, ensures, grades)` and is 100% invariant to
     rewriting `HintSidecar` (`hint_sidecar_contract_invariant`).

3. **Annotated Loop Verification Soundness (`verify_annotated_loop_sound`)**:
   - Mechanically checks entry (`requires → invariant`), inductive step (`invariant ∧ guard → invariant'`),
     ranking measure (`invariant ∧ guard → 0 ≤ decreases' < decreases`), bounds safety
     (`invariant ∧ guard → 0 ≤ accessIdx < bufLen`), and exit (`invariant ∧ ¬guard → ensures`)
     purely via `checkIntCutCert` and symbolic affine substitution (`LinExpr.subst`).
   - Certifies 3 concrete bounded loops (including a stride-2 loop requiring a Gomory `divCut` for
     bounds safety) and proves 5 fail-closed negative controls (`lying_invariant_rejected`,
     `non_decreasing_variant_rejected`, `invalid_integer_cut_rejected`, `weakened_ensures_rejected`,
     `bad_parity_cut_rejected`).
-/

namespace NobleHintCutSem

/-! ## 1. Linear Integer Expressions (`LinExpr`), Evaluation & Algebraic Lemmas -/

/-- Canonical linear form over integer variables `ρ : Nat → Int`:
    `eval e ρ = e.const + ∑_i e.coeffs[i] * ρ(i)`.
    Every linear inequality `lhs ≤ rhs` is normalized as `e ≤ 0` (`(lhs - rhs).eval ρ ≤ 0`). -/
structure LinExpr where
  coeffs : List Int
  const : Int
  deriving DecidableEq, Repr

/-- Evaluate variable coefficient list starting at variable index `idx`. -/
def evalCoeffs : List Int → Nat → (Nat → Int) → Int
  | [], _, _ => 0
  | c :: cs, idx, ρ => c * ρ idx + evalCoeffs cs (idx + 1) ρ

/-- Evaluate a `LinExpr` under integer environment `ρ`. -/
def LinExpr.eval (e : LinExpr) (ρ : Nat → Int) : Int :=
  e.const + evalCoeffs e.coeffs 0 ρ

/-- Zero linear expression (`0`). -/
def LinExpr.zero : LinExpr := { coeffs := [], const := 0 }

/-- Constant linear expression (`c`). -/
def LinExpr.ofInt (c : Int) : LinExpr := { coeffs := [], const := c }

/-- Build coefficient list `[0, ..., 0, 1]` with `1` at index `v`. -/
def unitCoeffs : Nat → List Int
  | 0 => [1]
  | n + 1 => 0 :: unitCoeffs n

/-- Single variable linear expression (`x_v`). -/
def LinExpr.var (v : Nat) : LinExpr := { coeffs := unitCoeffs v, const := 0 }

/-- Pointwise addition of coefficient lists. -/
def addCoeffs : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

/-- Add two linear expressions. -/
def LinExpr.add (a b : LinExpr) : LinExpr :=
  { coeffs := addCoeffs a.coeffs b.coeffs, const := a.const + b.const }

/-- Scale a coefficient list by `k : Int`. -/
def scaleCoeffs (k : Int) : List Int → List Int
  | [] => []
  | c :: cs => (k * c) :: scaleCoeffs k cs

/-- Scale a linear expression by `k : Int`. -/
def LinExpr.scale (k : Int) (e : LinExpr) : LinExpr :=
  { coeffs := scaleCoeffs k e.coeffs, const := k * e.const }

/-- Negate a linear expression (`-e`). -/
def LinExpr.neg (e : LinExpr) : LinExpr := e.scale (-1)

/-- Subtract two linear expressions (`a - b`). -/
def LinExpr.sub (a b : LinExpr) : LinExpr := a.add b.neg

/-- Integer strict negation of `e ≤ 0`: in `Int`, `¬ (e ≤ 0) ↔ 1 - e ≤ 0`. -/
def strictNeg (e : LinExpr) : LinExpr := (LinExpr.ofInt 1).sub e

/-- Check whether every coefficient in a list is zero. -/
def allZero : List Int → Bool
  | [] => true
  | c :: cs => (c == 0) && allZero cs

/-- Check whether every coefficient in a list is divisible by `k`. -/
def allDivisible (k : Int) : List Int → Bool
  | [] => true
  | c :: cs => (c % k == 0) && allDivisible k cs

/-- Divide every coefficient in a list by `k` (using `Int.ediv`). -/
def divCoeffs (k : Int) : List Int → List Int
  | [] => []
  | c :: cs => (c / k) :: divCoeffs k cs

/-- Non-negative integer linear combination `∑_i w_i * h_i`. -/
def linComb : List Nat → List LinExpr → LinExpr
  | [], _ => LinExpr.zero
  | _, [] => LinExpr.zero
  | w :: ws, h :: hs => (h.scale (Int.ofNat w)).add (linComb ws hs)

private theorem evalCoeffs_add (as bs : List Int) (idx : Nat) (ρ : Nat → Int) :
    evalCoeffs (addCoeffs as bs) idx ρ = evalCoeffs as idx ρ + evalCoeffs bs idx ρ := by
  induction as generalizing bs idx with
  | nil =>
    cases bs <;> simp [addCoeffs, evalCoeffs]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs, evalCoeffs]
    | cons b bs =>
      simp only [addCoeffs, evalCoeffs, ih]
      have hmul : (a + b) * ρ idx = a * ρ idx + b * ρ idx := Int.add_mul a b (ρ idx)
      omega

theorem LinExpr.eval_add (a b : LinExpr) (ρ : Nat → Int) :
    (a.add b).eval ρ = a.eval ρ + b.eval ρ := by
  simp only [LinExpr.eval, LinExpr.add, evalCoeffs_add]
  omega

private theorem evalCoeffs_scale (k : Int) (cs : List Int) (idx : Nat) (ρ : Nat → Int) :
    evalCoeffs (scaleCoeffs k cs) idx ρ = k * evalCoeffs cs idx ρ := by
  induction cs generalizing idx with
  | nil => simp [scaleCoeffs, evalCoeffs]
  | cons c cs ih =>
    simp only [scaleCoeffs, evalCoeffs, ih]
    rw [Int.mul_add, Int.mul_assoc]

theorem LinExpr.eval_scale (k : Int) (e : LinExpr) (ρ : Nat → Int) :
    (e.scale k).eval ρ = k * e.eval ρ := by
  simp only [LinExpr.eval, LinExpr.scale, evalCoeffs_scale]
  rw [Int.mul_add]

theorem LinExpr.eval_neg (e : LinExpr) (ρ : Nat → Int) :
    e.neg.eval ρ = -e.eval ρ := by
  rw [LinExpr.neg, LinExpr.eval_scale]
  omega

theorem LinExpr.eval_sub (a b : LinExpr) (ρ : Nat → Int) :
    (a.sub b).eval ρ = a.eval ρ - b.eval ρ := by
  rw [LinExpr.sub, LinExpr.eval_add, LinExpr.eval_neg]
  omega

theorem LinExpr.eval_zero (ρ : Nat → Int) : LinExpr.zero.eval ρ = 0 := by
  simp [LinExpr.zero, LinExpr.eval, evalCoeffs]

theorem LinExpr.eval_ofInt (c : Int) (ρ : Nat → Int) : (LinExpr.ofInt c).eval ρ = c := by
  simp [LinExpr.ofInt, LinExpr.eval, evalCoeffs]

private theorem evalCoeffs_unit (v idx : Nat) (ρ : Nat → Int) :
    evalCoeffs (unitCoeffs v) idx ρ = ρ (idx + v) := by
  induction v generalizing idx with
  | zero =>
    simp [unitCoeffs, evalCoeffs]
  | succ v ih =>
    simp only [unitCoeffs, evalCoeffs, Int.zero_mul, Int.zero_add, ih]
    have hidx : idx + 1 + v = idx + (v + 1) := by omega
    rw [hidx]

theorem LinExpr.eval_var (v : Nat) (ρ : Nat → Int) : (LinExpr.var v).eval ρ = ρ v := by
  simp [LinExpr.var, LinExpr.eval, evalCoeffs_unit]

theorem eval_strictNeg (e : LinExpr) (ρ : Nat → Int) :
    (strictNeg e).eval ρ = 1 - e.eval ρ := by
  rw [strictNeg, LinExpr.eval_sub, LinExpr.eval_ofInt]

private theorem evalCoeffs_allZero (cs : List Int) (idx : Nat) (ρ : Nat → Int)
    (h : allZero cs = true) : evalCoeffs cs idx ρ = 0 := by
  induction cs generalizing idx with
  | nil => simp [evalCoeffs]
  | cons c cs ih =>
    simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hc, hcs⟩
    simp only [evalCoeffs, hc, Int.zero_mul, Int.zero_add]
    exact ih (idx + 1) hcs

private theorem evalCoeffs_div (k : Int) (cs : List Int) (idx : Nat) (ρ : Nat → Int)
    (h : allDivisible k cs = true) :
    evalCoeffs cs idx ρ = k * evalCoeffs (divCoeffs k cs) idx ρ := by
  induction cs generalizing idx with
  | nil => simp [divCoeffs, evalCoeffs]
  | cons c cs ih =>
    simp only [allDivisible, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hc, hcs⟩
    simp only [divCoeffs, evalCoeffs]
    have hdiv : k * (c / k) = c := by
      have hrem := Int.mul_ediv_add_emod c k
      omega
    rw [ih (idx + 1) hcs, Int.mul_add, ← Int.mul_assoc, hdiv]

private theorem int_mul_nonpos_of_nat (w : Nat) (x : Int) (hx : x ≤ 0) :
    Int.ofNat w * x ≤ 0 := by
  have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
  have h := Int.mul_le_mul_of_nonneg_left hx hw
  simp only [Int.mul_zero] at h
  exact h

private theorem linComb_nonpos (weights : List Nat) (hyps : List LinExpr) (ρ : Nat → Int)
    (hhyps : ∀ h ∈ hyps, h.eval ρ ≤ 0) :
    (linComb weights hyps).eval ρ ≤ 0 := by
  induction weights generalizing hyps with
  | nil =>
    simp [linComb, LinExpr.eval_zero]
  | cons w ws ih =>
    cases hyps with
    | nil =>
      simp [linComb, LinExpr.eval_zero]
    | cons h hs =>
      simp only [linComb, LinExpr.eval_add, LinExpr.eval_scale]
      have hh : h.eval ρ ≤ 0 := hhyps h (List.Mem.head hs)
      have htail : (linComb ws hs).eval ρ ≤ 0 :=
        ih hs (fun x hx => hhyps x (List.Mem.tail h hx))
      have hscaled : Int.ofNat w * h.eval ρ ≤ 0 := int_mul_nonpos_of_nat w (h.eval ρ) hh
      omega

private theorem int_div_tighten (k s m : Int) (hk : 0 < k) (h : k * s ≤ m) :
    s ≤ m / k := by
  have h1 : k * (m / k) + m % k = m := Int.mul_ediv_add_emod m k
  have h2 : m % k < k := Int.emod_lt_of_pos m hk
  have h3 : 0 ≤ m % k := Int.emod_nonneg m (by omega)
  by_cases hle : s ≤ m / k
  · exact hle
  · have hge : m / k + 1 ≤ s := by omega
    have hmul : k * (m / k + 1) ≤ k * s := Int.mul_le_mul_of_nonneg_left hge (by omega)
    have hmul' : k * (m / k) + k ≤ k * s := by
      rw [Int.mul_add, Int.mul_one] at hmul
      exact hmul
    omega

private theorem parity_contradiction (s c : Int) (h0 : 2 * s + c = 0) (hodd : c % 2 = 1) :
    False := by
  omega

/-! ## 2. Micromega Integer-Cut & Case-Split Reflective LIA Checker -/

/-- Reflective Micromega integer-cut LIA certificate tree.
    Every constructor represents an elementary, kernel-checked inference over `Int`
    (zero `omega` invocations at check time). -/
inductive IntCutCert where
  /-- Pure rational Farkas combination: `target - ∑ w_i * h_i` has zero variable coeffs and `const ≤ 0`. -/
  | farkas (weights : List Nat)
  /-- Pure rational Farkas refutation: `∑ w_i * h_i` has zero variable coeffs and `const > 0` (`False`). -/
  | farkasFalse (weights : List Nat)
  /-- Gomory / integer division tightening cut:
      from `comb = ∑ w_i * h_i ≤ 0` with `k > 0` dividing all coeffs of `comb`,
      derive `(comb.coeffs / k) · ρ - ((-comb.const) / k) ≤ 0` and continue with `next`. -/
  | divCut (weights : List Nat) (k : Int) (next : IntCutCert)
  /-- Parity contradiction cut (`2 * e = 2 * k + 1 ⇒ False`):
      `c1 = ∑ wLo_i * h_i ≤ 0`, `c2 = ∑ wHi_i * h_i ≤ 0`, `c1 + c2 = 0` (so `c1 = 0`),
      all coeffs of `c1` are even, and `c1.const % 2 = 1`. -/
  | parityCut (weightsLo : List Nat) (weightsHi : List Nat)
  /-- Finite integer case-enumeration split: branch on `expr ≤ k` vs `expr ≥ k + 1`. -/
  | caseSplit (expr : LinExpr) (k : Int) (leBranch : IntCutCert) (geBranch : IntCutCert)
  deriving DecidableEq, Repr

/-- Pure rational Farkas checker (no integer cuts or case splits). -/
def checkPureFarkas (hyps : List LinExpr) (target : LinExpr) (weights : List Nat) : Bool :=
  let diff := target.sub (linComb weights hyps)
  allZero diff.coeffs && decide (diff.const ≤ 0)

/-- Reflective Micromega integer-cut & case-split checker.
    Evaluates strictly by pure kernel reduction (`rfl` / `decide`). -/
def checkIntCutCert (hyps : List LinExpr) (target : LinExpr) : IntCutCert → Bool
  | .farkas weights =>
      checkPureFarkas hyps target weights
  | .farkasFalse weights =>
      let comb := linComb weights hyps
      allZero comb.coeffs && decide (0 < comb.const)
  | .divCut weights k next =>
      if decide (0 < k) then
        let comb := linComb weights hyps
        if allDivisible k comb.coeffs then
          let cut : LinExpr := {
            coeffs := divCoeffs k comb.coeffs
            const := -((-comb.const) / k)
          }
          checkIntCutCert (hyps ++ [cut]) target next
        else
          false
      else
        false
  | .parityCut weightsLo weightsHi =>
      let c1 := linComb weightsLo hyps
      let c2 := linComb weightsHi hyps
      let sum := c1.add c2
      allZero sum.coeffs && decide (sum.const = 0) &&
        allDivisible 2 c1.coeffs && decide (c1.const % 2 = 1)
  | .caseSplit expr k leBranch geBranch =>
      let leHyp := expr.sub (LinExpr.ofInt k)
      let geHyp := (LinExpr.ofInt (k + 1)).sub expr
      checkIntCutCert (hyps ++ [leHyp]) target leBranch &&
        checkIntCutCert (hyps ++ [geHyp]) target geBranch

private theorem checkPureFarkas_sound (hyps : List LinExpr) (target : LinExpr)
    (weights : List Nat) (hchk : checkPureFarkas hyps target weights = true)
    (ρ : Nat → Int) (hhyps : ∀ h ∈ hyps, h.eval ρ ≤ 0) :
    target.eval ρ ≤ 0 := by
  simp only [checkPureFarkas, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hzero, hconst⟩
  have hcomb : (linComb weights hyps).eval ρ ≤ 0 := linComb_nonpos weights hyps ρ hhyps
  have hdiffEval : (target.sub (linComb weights hyps)).eval ρ =
      (target.sub (linComb weights hyps)).const := by
    simp only [LinExpr.eval, evalCoeffs_allZero _ 0 ρ hzero, Int.add_zero]
  rw [LinExpr.eval_sub] at hdiffEval
  omega

private theorem checkFarkasFalse_sound (hyps : List LinExpr) (weights : List Nat)
    (hchk : (allZero (linComb weights hyps).coeffs && decide (0 < (linComb weights hyps).const)) = true)
    (ρ : Nat → Int) (hhyps : ∀ h ∈ hyps, h.eval ρ ≤ 0) :
    False := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hzero, hpos⟩
  have hcomb : (linComb weights hyps).eval ρ ≤ 0 := linComb_nonpos weights hyps ρ hhyps
  have heval : (linComb weights hyps).eval ρ = (linComb weights hyps).const := by
    simp only [LinExpr.eval, evalCoeffs_allZero _ 0 ρ hzero, Int.add_zero]
  omega

private theorem checkDivCut_step_sound (hyps : List LinExpr) (weights : List Nat) (k : Int)
    (hk : 0 < k) (hdiv : allDivisible k (linComb weights hyps).coeffs = true)
    (ρ : Nat → Int) (hhyps : ∀ h ∈ hyps, h.eval ρ ≤ 0) :
    let comb := linComb weights hyps
    let cut : LinExpr := { coeffs := divCoeffs k comb.coeffs, const := -((-comb.const) / k) }
    cut.eval ρ ≤ 0 := by
  intro comb cut
  have hcomb : comb.eval ρ ≤ 0 := linComb_nonpos weights hyps ρ hhyps
  have hevalComb : comb.eval ρ = comb.const + k * evalCoeffs (divCoeffs k comb.coeffs) 0 ρ := by
    simp only [LinExpr.eval, evalCoeffs_div k comb.coeffs 0 ρ hdiv]
  have hmul : k * evalCoeffs (divCoeffs k comb.coeffs) 0 ρ ≤ -comb.const := by omega
  have htight : evalCoeffs (divCoeffs k comb.coeffs) 0 ρ ≤ (-comb.const) / k :=
    int_div_tighten k _ (-comb.const) hk hmul
  simp only [cut, LinExpr.eval]
  omega

private theorem checkParityCut_sound (hyps : List LinExpr) (wLo wHi : List Nat)
    (hzero : allZero ((linComb wLo hyps).add (linComb wHi hyps)).coeffs = true)
    (hsumConst : ((linComb wLo hyps).add (linComb wHi hyps)).const = 0)
    (heven : allDivisible 2 (linComb wLo hyps).coeffs = true)
    (hodd : (linComb wLo hyps).const % 2 = 1)
    (ρ : Nat → Int) (hhyps : ∀ h ∈ hyps, h.eval ρ ≤ 0) :
    False := by
  let c1 := linComb wLo hyps
  let c2 := linComb wHi hyps
  have hc1 : c1.eval ρ ≤ 0 := linComb_nonpos wLo hyps ρ hhyps
  have hc2 : c2.eval ρ ≤ 0 := linComb_nonpos wHi hyps ρ hhyps
  have hsumEval : (c1.add c2).eval ρ = 0 := by
    dsimp only [c1, c2]
    rw [LinExpr.eval, evalCoeffs_allZero _ 0 ρ hzero, Int.add_zero]
    exact hsumConst
  rw [LinExpr.eval_add] at hsumEval
  have hc1Zero : c1.eval ρ = 0 := by omega
  have hc1Decomp : c1.eval ρ = c1.const + 2 * evalCoeffs (divCoeffs 2 c1.coeffs) 0 ρ := by
    simp only [LinExpr.eval, evalCoeffs_div 2 c1.coeffs 0 ρ heven]
  have hpar : 2 * evalCoeffs (divCoeffs 2 c1.coeffs) 0 ρ + c1.const = 0 := by omega
  exact parity_contradiction _ c1.const hpar hodd

/-- **Core Soundness Theorem (`checkIntCutCert_sound`)**:
    Every passing `IntCutCert` is a mathematically sound linear integer arithmetic implication
    over `Int` (strictly pure Lean kernel, zero `omega` tactics at check time). -/
theorem checkIntCutCert_sound
    (hyps : List LinExpr) (target : LinExpr) (cert : IntCutCert)
    (hchk : checkIntCutCert hyps target cert = true) :
    ∀ ρ : Nat → Int, (∀ h ∈ hyps, h.eval ρ ≤ 0) → target.eval ρ ≤ 0 := by
  induction cert generalizing hyps with
  | farkas weights =>
    intro ρ hhyps
    exact checkPureFarkas_sound hyps target weights hchk ρ hhyps
  | farkasFalse weights =>
    intro ρ hhyps
    exact False.elim (checkFarkasFalse_sound hyps weights hchk ρ hhyps)
  | divCut weights k next ih =>
    intro ρ hhyps
    simp only [checkIntCutCert] at hchk
    by_cases hk : 0 < k
    · simp only [decide_eq_true hk, ↓reduceIte] at hchk
      cases hdiv : allDivisible k (linComb weights hyps).coeffs with
      | false => simp [hdiv] at hchk
      | true =>
        simp only [hdiv, ↓reduceIte] at hchk
        have hcut : ({ coeffs := divCoeffs k (linComb weights hyps).coeffs,
                       const := -((-(linComb weights hyps).const) / k) } : LinExpr).eval ρ ≤ 0 :=
          checkDivCut_step_sound hyps weights k hk hdiv ρ hhyps
        apply ih _ hchk ρ
        intro h hh
        rw [List.mem_append, List.mem_singleton] at hh
        rcases hh with hh | rfl
        · exact hhyps h hh
        · exact hcut
    · simp [hk] at hchk
  | parityCut wLo wHi =>
    intro ρ hhyps
    simp only [checkIntCutCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hzero, hsumConst⟩, heven⟩, hodd⟩
    exact False.elim (checkParityCut_sound hyps wLo wHi hzero hsumConst heven hodd ρ hhyps)
  | caseSplit expr k leBranch geBranch ihLe ihGe =>
    intro ρ hhyps
    simp only [checkIntCutCert, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hleChk, hgeChk⟩
    by_cases hcmp : expr.eval ρ ≤ k
    · apply ihLe _ hleChk ρ
      intro h hh
      rw [List.mem_append, List.mem_singleton] at hh
      rcases hh with hh | rfl
      · exact hhyps h hh
      · rw [LinExpr.eval_sub, LinExpr.eval_ofInt]
        omega
    · apply ihGe _ hgeChk ρ
      intro h hh
      rw [List.mem_append, List.mem_singleton] at hh
      rcases hh with hh | rfl
      · exact hhyps h hh
      · rw [LinExpr.eval_sub, LinExpr.eval_ofInt]
        omega

/-! ## 3. Concrete Micromega Witnesses (Rational Gap, Gomory Cut, Parity Cut, Case Split) -/

/-- Hypothesis `2*i ≤ 2*n - 1` encoded as `2*i - 2*n + 1 ≤ 0` (`var 0 = i`, `var 1 = n`). -/
def hyp_2i_le_2n_sub_1 : LinExpr := { coeffs := [2, -2], const := 1 }

/-- Target `i ≤ n - 1` encoded as `i - n + 1 ≤ 0` (`var 0 = i`, `var 1 = n`). -/
def target_i_le_n_sub_1 : LinExpr := { coeffs := [1, -1], const := 1 }

/-- Micromega Gomory cut certificate proving `2*i ≤ 2*n - 1 → i ≤ n - 1`. -/
def cert_rational_gap : IntCutCert :=
  .divCut [1] 2 (.farkas [0, 1])

/-- Reflective check passes by pure kernel reduction (`rfl`). -/
theorem integer_cut_solves_rational_gap_check :
    checkIntCutCert [hyp_2i_le_2n_sub_1] target_i_le_n_sub_1 cert_rational_gap = true := rfl

/-- **Concrete Integer-Gap Witness (`integer_cut_solves_rational_gap`)**:
    Proves `∀ i n : Int, 2 * i ≤ 2 * n - 1 → i ≤ n - 1` purely via `checkIntCutCert_sound`
    and kernel `rfl` (which pure rational Farkas alone cannot prove!). -/
theorem integer_cut_solves_rational_gap (i n : Int) (h : 2 * i ≤ 2 * n - 1) :
    i ≤ n - 1 := by
  let ρ : Nat → Int := fun v => match v with | 0 => i | 1 => n | _ => 0
  have hsound := checkIntCutCert_sound
    [hyp_2i_le_2n_sub_1] target_i_le_n_sub_1 cert_rational_gap
    integer_cut_solves_rational_gap_check ρ
  have hhyps : ∀ e ∈ [hyp_2i_le_2n_sub_1], e.eval ρ ≤ 0 := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    simp [hyp_2i_le_2n_sub_1, LinExpr.eval, evalCoeffs, ρ]
    omega
  have hres := hsound hhyps
  simp [target_i_le_n_sub_1, LinExpr.eval, evalCoeffs, ρ] at hres
  omega

private theorem linComb_nil_right (ws : List Nat) : linComb ws [] = LinExpr.zero := by
  cases ws <;> rfl

/-- **Rational Farkas Impossibility Theorem (`pure_farkas_cannot_prove_rational_gap`)**:
    Proves NO pure rational Farkas weight vector `weights` can prove `2*i ≤ 2*n - 1 → i ≤ n - 1`. -/
theorem pure_farkas_cannot_prove_rational_gap (weights : List Nat) :
    checkPureFarkas [hyp_2i_le_2n_sub_1] target_i_le_n_sub_1 weights = false := by
  cases weights with
  | nil => rfl
  | cons w ws =>
    simp only [checkPureFarkas, linComb, linComb_nil_right, hyp_2i_le_2n_sub_1, target_i_le_n_sub_1,
      LinExpr.sub, LinExpr.add, LinExpr.neg, LinExpr.scale, LinExpr.zero,
      scaleCoeffs, addCoeffs, allZero, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; left
    omega

/-- Concrete Gomory cut witness for `2 * x ≤ 3 → x ≤ 1`. -/
def cert_2x_le_3 : IntCutCert := .divCut [1] 2 (.farkas [0, 1])

theorem gomory_cut_2x_le_3_check :
    checkIntCutCert [{ coeffs := [2], const := -3 }] { coeffs := [1], const := -1 } cert_2x_le_3 = true := rfl

theorem gomory_cut_2x_le_3 (x : Int) (h : 2 * x ≤ 3) : x ≤ 1 := by
  let ρ : Nat → Int := fun v => match v with | 0 => x | _ => 0
  have hres := checkIntCutCert_sound
    [{ coeffs := [2], const := -3 }] { coeffs := [1], const := -1 }
    cert_2x_le_3 gomory_cut_2x_le_3_check ρ (by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      simp [LinExpr.eval, evalCoeffs, ρ]
      omega)
  simp [LinExpr.eval, evalCoeffs, ρ] at hres
  omega

/-- Concrete parity contradiction witness: `2 * e = 2 * k + 1 ⇒ False`. -/
def cert_parity_even_eq_odd : IntCutCert := .parityCut [1, 0] [0, 1]

theorem parity_cut_refutes_even_eq_odd_check :
    checkIntCutCert
      [{ coeffs := [2, -2], const := -1 }, { coeffs := [-2, 2], const := 1 }]
      (LinExpr.ofInt 1)
      cert_parity_even_eq_odd = true := rfl

theorem parity_cut_refutes_even_eq_odd (e k : Int) (h : 2 * e = 2 * k + 1) : False := by
  let ρ : Nat → Int := fun v => match v with | 0 => e | 1 => k | _ => 0
  have hres := checkIntCutCert_sound
    [{ coeffs := [2, -2], const := -1 }, { coeffs := [-2, 2], const := 1 }]
    (LinExpr.ofInt 1)
    cert_parity_even_eq_odd
    parity_cut_refutes_even_eq_odd_check ρ (by
      intro h0 hh0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh0
      rcases hh0 with rfl | rfl <;>
        (simp [LinExpr.eval, evalCoeffs, ρ]; omega))
  simp [LinExpr.eval_ofInt] at hres

/-- Concrete finite case-enumeration witness:
    `2*x ≤ 3 ∧ 1 ≤ x → x ≤ 1` discharged via `caseSplit` on `x ≤ 1 ∨ x ≥ 2`. -/
def cert_case_split_enum : IntCutCert :=
  .caseSplit (LinExpr.var 0) 1 (.farkas [0, 0, 1]) (.farkasFalse [1, 0, 2])

theorem case_split_discharges_integer_enum_check :
    checkIntCutCert
      [{ coeffs := [2], const := -3 }, { coeffs := [-1], const := 1 }]
      { coeffs := [1], const := -1 }
      cert_case_split_enum = true := rfl

theorem case_split_discharges_integer_enum (x : Int) (h1 : 2 * x ≤ 3) (h2 : 1 ≤ x) : x ≤ 1 := by
  let ρ : Nat → Int := fun v => match v with | 0 => x | _ => 0
  have hres := checkIntCutCert_sound
    [{ coeffs := [2], const := -3 }, { coeffs := [-1], const := 1 }]
    { coeffs := [1], const := -1 }
    cert_case_split_enum
    case_split_discharges_integer_enum_check ρ (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        (simp [LinExpr.eval, evalCoeffs, ρ]; omega))
  simp [LinExpr.eval, evalCoeffs, ρ] at hres
  omega

/-! ## 4. Symbolic Affine Substitution & Executable Loop Semantics -/

/-- A linear SSA phi-node assignment `var[dstVar] := rhs`. -/
structure LinAssign where
  dstVar : Nat
  rhs : LinExpr
  deriving DecidableEq, Repr

/-- Lookup the assigned RHS for variable `v` in an update list. -/
def lookupUpdate : List LinAssign → Nat → Option LinExpr
  | [], _ => none
  | a :: rest, v => if a.dstVar == v then some a.rhs else lookupUpdate rest v

/-- Simultaneously apply a list of linear SSA assignments to state `ρ`. -/
def applyUpdates (updates : List LinAssign) (ρ : Nat → Int) (v : Nat) : Int :=
  match lookupUpdate updates v with
  | some rhs => rhs.eval ρ
  | none => ρ v

/-- Symbolic substitution of `updates` across a coefficient list starting at `idx`. -/
def substCoeffs (updates : List LinAssign) : List Int → Nat → LinExpr
  | [], _ => LinExpr.zero
  | c :: cs, idx =>
    let varExpr := match lookupUpdate updates idx with
      | some rhs => rhs
      | none => LinExpr.var idx
    (varExpr.scale c).add (substCoeffs updates cs (idx + 1))

/-- Exact symbolic substitution `e[updates]`. -/
def LinExpr.subst (updates : List LinAssign) (e : LinExpr) : LinExpr :=
  (LinExpr.ofInt e.const).add (substCoeffs updates e.coeffs 0)

private theorem eval_substCoeffs (updates : List LinAssign) (cs : List Int) (idx : Nat)
    (ρ : Nat → Int) :
    (substCoeffs updates cs idx).eval ρ = evalCoeffs cs idx (applyUpdates updates ρ) := by
  induction cs generalizing idx with
  | nil => simp [substCoeffs, evalCoeffs, LinExpr.eval_zero]
  | cons c cs ih =>
    simp only [substCoeffs, evalCoeffs, LinExpr.eval_add, LinExpr.eval_scale, ih]
    unfold applyUpdates
    cases hlu : lookupUpdate updates idx with
    | none => simp [LinExpr.eval_var]
    | some rhs => simp

/-- **Exact Substitution Soundness (`LinExpr.eval_subst`)**:
    Evaluating the symbolically substituted expression in pre-state `ρ` equals
    evaluating the original expression in post-state `applyUpdates updates ρ`. -/
theorem LinExpr.eval_subst (updates : List LinAssign) (e : LinExpr) (ρ : Nat → Int) :
    (e.subst updates).eval ρ = e.eval (applyUpdates updates ρ) := by
  rw [LinExpr.subst, LinExpr.eval_add, LinExpr.eval_ofInt, eval_substCoeffs, LinExpr.eval]

/-- Executable Noble SSA bounded loop body — contains ZERO contracts and ZERO hints. -/
structure ExecLoopFn where
  name : String
  numVars : Nat
  /-- Loop guard in `≤ 0` form (`guard.eval ρ ≤ 0` enters loop iteration). -/
  guard : LinExpr
  /-- Accessed buffer index expression inside loop body. -/
  accessIdx : LinExpr
  /-- Accessed buffer length expression inside loop body. -/
  bufLen : LinExpr
  /-- Simultaneous SSA phi-node updates per loop iteration. -/
  stepUpdates : List LinAssign
  /-- Exact executable instruction count of the loop body. -/
  execInstrCount : Nat
  deriving DecidableEq, Repr

/-- Single loop iteration state transition. -/
def execLoopStep (fn : ExecLoopFn) (ρ : Nat → Int) : Nat → Int :=
  applyUpdates fn.stepUpdates ρ

/-- Memory bounds-safety predicate at state `ρ`: `0 ≤ accessIdx < bufLen`. -/
def boundsSafeAt (fn : ExecLoopFn) (ρ : Nat → Int) : Prop :=
  0 ≤ fn.accessIdx.eval ρ ∧ fn.accessIdx.eval ρ < fn.bufLen.eval ρ

/-- Bounded-fuel operational semantics for `ExecLoopFn`, returning `(steps, finalState)`. -/
def execLoopFuel (fn : ExecLoopFn) (ρ : Nat → Int) : Nat → Option (Nat × (Nat → Int))
  | 0 => none
  | fuel + 1 =>
    if fn.guard.eval ρ ≤ 0 then
      match execLoopFuel fn (execLoopStep fn ρ) fuel with
      | some (steps, ρ_final) => some (steps + 1, ρ_final)
      | none => none
    else
      some (0, ρ)

/-- Predicate asserting every executed loop iteration satisfies `0 ≤ accessIdx < bufLen`. -/
def allStepsBoundsSafe (fn : ExecLoopFn) (ρ : Nat → Int) : Nat → Prop
  | 0 => True
  | fuel + 1 =>
    if fn.guard.eval ρ ≤ 0 then
      boundsSafeAt fn ρ ∧ allStepsBoundsSafe fn (execLoopStep fn ρ) fuel
    else
      True

/-! ## 5. Declarative Contracts, Untrusted Hint Sidecars, Ghost Erasure & Hash Invariance -/

/-- Sparse resource grades (bounded steps, bounded stack bytes). -/
structure SparseGrades where
  maxSteps : Nat
  maxStackBytes : Nat
  deriving DecidableEq, Repr

/-- Strictly declarative contract (`requires`, `ensures`, `grades`).
    Red Line (Fable §4): ZERO `lemma { ... }` proof-term/tactic language and ZERO hints! -/
structure ContractSpec where
  requires : List LinExpr
  ensures : List LinExpr
  grades : SparseGrades
  deriving DecidableEq, Repr

/-- Untrusted proof-hint sidecar (outside `spec_id` and `contract_id`, 100% erased before codegen). -/
structure HintSidecar where
  invariant : List LinExpr
  decreases : LinExpr
  entryCerts : List IntCutCert
  stepCerts : List IntCutCert
  variantNonNegCert : IntCutCert
  variantDecreaseCert : IntCutCert
  boundsLoCert : IntCutCert
  boundsHiCert : IntCutCert
  exitCerts : List IntCutCert
  deriving DecidableEq, Repr

/-- Annotated Noble SSA loop function pairing executable body, declarative contract, and hint sidecar. -/
structure AnnotatedFn where
  body : ExecLoopFn
  contract : ContractSpec
  hints : HintSidecar
  deriving DecidableEq, Repr

/-- Interleaved instruction stream combining executable SSA ops and ghost contract/hint markers. -/
inductive AnnotatedInstr where
  | execOp (opcode : Nat)
  | ghostRequires (e : LinExpr)
  | ghostEnsures (e : LinExpr)
  | ghostInvariant (e : LinExpr)
  | ghostDecreases (e : LinExpr)
  | ghostCutCert (c : IntCutCert)
  deriving DecidableEq, Repr

/-- Ghost erasure over an interleaved instruction stream: strips 100% of ghost markers. -/
def eraseInstrStream : List AnnotatedInstr → List Nat
  | [] => []
  | .execOp op :: rest => op :: eraseInstrStream rest
  | .ghostRequires _ :: rest => eraseInstrStream rest
  | .ghostEnsures _ :: rest => eraseInstrStream rest
  | .ghostInvariant _ :: rest => eraseInstrStream rest
  | .ghostDecreases _ :: rest => eraseInstrStream rest
  | .ghostCutCert _ :: rest => eraseInstrStream rest

/-- Generate canonical executable op stream of length `n`. -/
def mkExecOps : Nat → List AnnotatedInstr
  | 0 => []
  | n + 1 => .execOp n :: mkExecOps n

/-- Generate expected erased opcodes of length `n`. -/
def mkErasedOpcodes : Nat → List Nat
  | 0 => []
  | n + 1 => n :: mkErasedOpcodes n

/-- Construct the full annotated instruction stream for `f : AnnotatedFn`
    (contract ghosts + hint sidecar ghosts + executable loop ops). -/
def buildAnnotatedStream (f : AnnotatedFn) : List AnnotatedInstr :=
  (f.contract.requires.map AnnotatedInstr.ghostRequires) ++
  (f.hints.invariant.map AnnotatedInstr.ghostInvariant) ++
  [.ghostDecreases f.hints.decreases] ++
  (f.hints.entryCerts.map AnnotatedInstr.ghostCutCert) ++
  (f.hints.stepCerts.map AnnotatedInstr.ghostCutCert) ++
  [.ghostCutCert f.hints.variantNonNegCert,
   .ghostCutCert f.hints.variantDecreaseCert,
   .ghostCutCert f.hints.boundsLoCert,
   .ghostCutCert f.hints.boundsHiCert] ++
  mkExecOps f.body.execInstrCount ++
  (f.contract.ensures.map AnnotatedInstr.ghostEnsures) ++
  (f.hints.exitCerts.map AnnotatedInstr.ghostCutCert)

/-- Erase all contracts and proof-hint sidecars to the pure executable loop body. -/
def eraseHints (f : AnnotatedFn) : ExecLoopFn := f.body

/-- Content-addressed `contract_id` depends strictly on `(requires, ensures, grades)` —
    never on `HintSidecar`! Parameterized over any collision-resistant hash function `H` (e.g. BLAKE3). -/
def contractId {α : Type} (H : ContractSpec → α) (f : AnnotatedFn) : α :=
  H f.contract

private theorem eraseInstrStream_append (a b : List AnnotatedInstr) :
    eraseInstrStream (a ++ b) = eraseInstrStream a ++ eraseInstrStream b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [eraseInstrStream, ih]

private theorem eraseInstrStream_map_ghostReq (es : List LinExpr) :
    eraseInstrStream (es.map AnnotatedInstr.ghostRequires) = [] := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [eraseInstrStream, ih]

private theorem eraseInstrStream_map_ghostEns (es : List LinExpr) :
    eraseInstrStream (es.map AnnotatedInstr.ghostEnsures) = [] := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [eraseInstrStream, ih]

private theorem eraseInstrStream_map_ghostInv (es : List LinExpr) :
    eraseInstrStream (es.map AnnotatedInstr.ghostInvariant) = [] := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [eraseInstrStream, ih]

private theorem eraseInstrStream_map_ghostCert (cs : List IntCutCert) :
    eraseInstrStream (cs.map AnnotatedInstr.ghostCutCert) = [] := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp [eraseInstrStream, ih]

private theorem eraseInstrStream_mkExecOps (n : Nat) :
    eraseInstrStream (mkExecOps n) = mkErasedOpcodes n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mkExecOps, mkErasedOpcodes, eraseInstrStream, ih]

private theorem mkErasedOpcodes_length (n : Nat) :
    (mkErasedOpcodes n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mkErasedOpcodes, ih]

private theorem eraseInstrStream_buildAnnotatedStream (f : AnnotatedFn) :
    eraseInstrStream (buildAnnotatedStream f) = mkErasedOpcodes f.body.execInstrCount := by
  simp only [buildAnnotatedStream, eraseInstrStream_append,
    eraseInstrStream_map_ghostReq, eraseInstrStream_map_ghostInv,
    eraseInstrStream_map_ghostCert, eraseInstrStream_map_ghostEns,
    eraseInstrStream_mkExecOps, eraseInstrStream, List.nil_append, List.append_nil]

/-- **Contract-ID Sidecar Invariance Theorem (`hint_sidecar_contract_invariant`)**:
    Replacing/rewriting `HintSidecar` leaves `contract_id` (under ANY hash `H`) and the
    erased executable body `eraseHints` 100% invariant! -/
theorem hint_sidecar_contract_invariant {α : Type} (H : ContractSpec → α)
    (f : AnnotatedFn) (h' : HintSidecar) :
    contractId H { f with hints := h' } = contractId H f ∧
    eraseHints { f with hints := h' } = eraseHints f :=
  ⟨rfl, rfl⟩

/-- **Ghost-Erasure & Zero-Runtime-Overhead Theorem (`erase_contracts_and_hints_zero_overhead`)**:
    1. Erasing contracts & hints removes 100% of ghost ops (`length = f.body.execInstrCount`,
       zero extra emitted instructions).
    2. Erased instruction stream is bit-for-bit identical under ANY `HintSidecar` rewrite `h'`.
    3. Erased executable semantics and runtime step count are identical (`0` extra runtime steps). -/
theorem erase_contracts_and_hints_zero_overhead
    (f : AnnotatedFn) (h' : HintSidecar) (ρ : Nat → Int) (fuel : Nat) :
    (eraseInstrStream (buildAnnotatedStream f)).length = f.body.execInstrCount ∧
    eraseInstrStream (buildAnnotatedStream { f with hints := h' }) =
      eraseInstrStream (buildAnnotatedStream f) ∧
    execLoopFuel (eraseHints f) ρ fuel = execLoopFuel f.body ρ fuel := by
  refine ⟨?_, ?_, rfl⟩
  · rw [eraseInstrStream_buildAnnotatedStream, mkErasedOpcodes_length]
  · rw [eraseInstrStream_buildAnnotatedStream, eraseInstrStream_buildAnnotatedStream]

/-! ## 6. Annotated Loop Verification & Soundness Theorem -/

/-- Check a paired list of target obligations and `IntCutCert`s against hypotheses `hyps`. -/
def checkAllCerts (hyps : List LinExpr) : List LinExpr → List IntCutCert → Bool
  | [], [] => true
  | t :: ts, c :: cs => checkIntCutCert hyps t c && checkAllCerts hyps ts cs
  | _, _ => false

private theorem checkAllCerts_sound (hyps targets : List LinExpr) (certs : List IntCutCert)
    (hchk : checkAllCerts hyps targets certs = true)
    (ρ : Nat → Int) (hhyps : ∀ h ∈ hyps, h.eval ρ ≤ 0) :
    ∀ t ∈ targets, t.eval ρ ≤ 0 := by
  induction targets generalizing certs with
  | nil =>
    intro t ht
    cases ht
  | cons t ts ih =>
    cases certs with
    | nil => simp [checkAllCerts] at hchk
    | cons c cs =>
      simp only [checkAllCerts, Bool.and_eq_true] at hchk
      rcases hchk with ⟨htChk, htsChk⟩
      intro x hx
      cases hx with
      | head => exact checkIntCutCert_sound hyps t c htChk ρ hhyps
      | tail _ hmem => exact ih cs htsChk x hmem

/-- Complete mechanical loop verifier driven purely by `checkIntCutCert`:
    checks entry (`requires → invariant`), step (`invariant ∧ guard → invariant'`),
    ranking measure (`invariant ∧ guard → 0 ≤ decreases' < decreases`),
    bounds safety (`invariant ∧ guard → 0 ≤ accessIdx < bufLen`),
    and exit (`invariant ∧ ¬guard → ensures`). -/
def verifyAnnotatedLoop (f : AnnotatedFn) : Bool :=
  let inv := f.hints.invariant
  let guardHyps := inv ++ [f.body.guard]
  let exitHyps := inv ++ [strictNeg f.body.guard]
  let decNext := f.hints.decreases.subst f.body.stepUpdates
  let entryOk := checkAllCerts f.contract.requires inv f.hints.entryCerts
  let stepOk := checkAllCerts guardHyps (inv.map (LinExpr.subst f.body.stepUpdates)) f.hints.stepCerts
  let varNonNegOk := checkIntCutCert guardHyps decNext.neg f.hints.variantNonNegCert
  let varDecOk := checkIntCutCert guardHyps ((decNext.sub f.hints.decreases).add (LinExpr.ofInt 1)) f.hints.variantDecreaseCert
  let boundsLoOk := checkIntCutCert guardHyps f.body.accessIdx.neg f.hints.boundsLoCert
  let boundsHiOk := checkIntCutCert guardHyps ((f.body.accessIdx.sub f.body.bufLen).add (LinExpr.ofInt 1)) f.hints.boundsHiCert
  let exitOk := checkAllCerts exitHyps f.contract.ensures f.hints.exitCerts
  entryOk && stepOk && varNonNegOk && varDecOk && boundsLoOk && boundsHiOk && exitOk

private theorem guard_hyps_hold (inv : List LinExpr) (guard : LinExpr) (ρ : Nat → Int)
    (hinv : ∀ e ∈ inv, e.eval ρ ≤ 0) (hg : guard.eval ρ ≤ 0) :
    ∀ h ∈ inv ++ [guard], h.eval ρ ≤ 0 := by
  intro h hh
  rw [List.mem_append, List.mem_singleton] at hh
  rcases hh with hh | rfl
  · exact hinv h hh
  · exact hg

private theorem exit_hyps_hold (inv : List LinExpr) (guard : LinExpr) (ρ : Nat → Int)
    (hinv : ∀ e ∈ inv, e.eval ρ ≤ 0) (hng : ¬ (guard.eval ρ ≤ 0)) :
    ∀ h ∈ inv ++ [strictNeg guard], h.eval ρ ≤ 0 := by
  intro h hh
  rw [List.mem_append, List.mem_singleton] at hh
  rcases hh with hh | rfl
  · exact hinv h hh
  · rw [eval_strictNeg]
    omega

private theorem loop_terminates_from_inv
    (f : AnnotatedFn)
    (hstep : ∀ ρ, (∀ h ∈ f.hints.invariant ++ [f.body.guard], h.eval ρ ≤ 0) →
      ∀ e ∈ f.hints.invariant, e.eval (execLoopStep f.body ρ) ≤ 0)
    (hvarNonNeg : ∀ ρ, (∀ h ∈ f.hints.invariant ++ [f.body.guard], h.eval ρ ≤ 0) →
      0 ≤ f.hints.decreases.eval (execLoopStep f.body ρ))
    (hvarDec : ∀ ρ, (∀ h ∈ f.hints.invariant ++ [f.body.guard], h.eval ρ ≤ 0) →
      f.hints.decreases.eval (execLoopStep f.body ρ) + 1 ≤ f.hints.decreases.eval ρ)
    (hbounds : ∀ ρ, (∀ h ∈ f.hints.invariant ++ [f.body.guard], h.eval ρ ≤ 0) →
      boundsSafeAt f.body ρ) :
    ∀ (n : Nat) (ρ : Nat → Int),
      (∀ e ∈ f.hints.invariant, e.eval ρ ≤ 0) →
      f.hints.decreases.eval ρ ≤ Int.ofNat n →
      ∃ steps ρ_final,
        execLoopFuel f.body ρ (n + 1) = some (steps, ρ_final) ∧
        allStepsBoundsSafe f.body ρ (n + 1) ∧
        ¬ (f.body.guard.eval ρ_final ≤ 0) ∧
        (∀ e ∈ f.hints.invariant, e.eval ρ_final ≤ 0) := by
  intro n
  induction n with
  | zero =>
    intro ρ hinv hdecLe
    by_cases hg : f.body.guard.eval ρ ≤ 0
    · have hgh := guard_hyps_hold f.hints.invariant f.body.guard ρ hinv hg
      have hnn := hvarNonNeg ρ hgh
      have hlt := hvarDec ρ hgh
      change f.hints.decreases.eval ρ ≤ 0 at hdecLe
      omega
    · refine ⟨0, ρ, ?_, ?_, hg, hinv⟩
      · simp [execLoopFuel, hg]
      · simp [allStepsBoundsSafe, hg]
  | succ k ih =>
    intro ρ hinv hdecLe
    by_cases hg : f.body.guard.eval ρ ≤ 0
    · have hgh := guard_hyps_hold f.hints.invariant f.body.guard ρ hinv hg
      have hinv' := hstep ρ hgh
      have hlt := hvarDec ρ hgh
      have hbd := hbounds ρ hgh
      have hdecNextLe : f.hints.decreases.eval (execLoopStep f.body ρ) ≤ Int.ofNat k := by
        have hcast : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        omega
      rcases ih (execLoopStep f.body ρ) hinv' hdecNextLe with ⟨steps', ρ_final, hexec, hsafe, hng, hinvF⟩
      refine ⟨steps' + 1, ρ_final, ?_, ?_, hng, hinvF⟩
      · rw [execLoopFuel]
        simp only [hg, ↓reduceIte, hexec]
      · rw [allStepsBoundsSafe]
        simp only [hg, ↓reduceIte]
        exact ⟨hbd, hsafe⟩
    · refine ⟨0, ρ, ?_, ?_, hg, hinv⟩
      · simp [execLoopFuel, hg]
      · simp [allStepsBoundsSafe, hg]

/-- **Annotated Loop Verification Soundness Theorem (`verify_annotated_loop_sound`)**:
    Whenever `verifyAnnotatedLoop f = true`, for ANY initial state `ρ₀` satisfying `requires`,
    the erased executable loop `eraseHints f`:
    1. Terminates in finite steps (`execLoopFuel = some (steps, ρ_final)`),
    2. Never violates memory bounds on ANY iteration (`0 ≤ accessIdx < bufLen`),
    3. Exits with `¬ guard` and satisfies 100% of `f.contract.ensures`. -/
theorem verify_annotated_loop_sound (f : AnnotatedFn)
    (hver : verifyAnnotatedLoop f = true)
    (ρ₀ : Nat → Int)
    (hreq : ∀ r ∈ f.contract.requires, r.eval ρ₀ ≤ 0) :
    ∃ fuel steps ρ_final,
      execLoopFuel (eraseHints f) ρ₀ fuel = some (steps, ρ_final) ∧
      allStepsBoundsSafe (eraseHints f) ρ₀ fuel ∧
      ¬ (f.body.guard.eval ρ_final ≤ 0) ∧
      (∀ e ∈ f.contract.ensures, e.eval ρ_final ≤ 0) := by
  unfold verifyAnnotatedLoop at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨⟨⟨⟨⟨⟨hentryOk, hstepOk⟩, hvarNonNegOk⟩, hvarDecOk⟩, hboundsLoOk⟩, hboundsHiOk⟩, hexitOk⟩
  have hinv0 : ∀ e ∈ f.hints.invariant, e.eval ρ₀ ≤ 0 :=
    checkAllCerts_sound f.contract.requires f.hints.invariant f.hints.entryCerts hentryOk ρ₀ hreq
  have hstep : ∀ ρ, (∀ h ∈ f.hints.invariant ++ [f.body.guard], h.eval ρ ≤ 0) →
      ∀ e ∈ f.hints.invariant, e.eval (execLoopStep f.body ρ) ≤ 0 := by
    intro ρ hgh e he
    have hmem : e.subst f.body.stepUpdates ∈ f.hints.invariant.map (LinExpr.subst f.body.stepUpdates) :=
      List.mem_map_of_mem (f := LinExpr.subst f.body.stepUpdates) he
    have hsub := checkAllCerts_sound _ _ _ hstepOk ρ hgh _ hmem
    rw [LinExpr.eval_subst] at hsub
    exact hsub
  have hvarNonNeg : ∀ ρ, (∀ h ∈ f.hints.invariant ++ [f.body.guard], h.eval ρ ≤ 0) →
      0 ≤ f.hints.decreases.eval (execLoopStep f.body ρ) := by
    intro ρ hgh
    have h := checkIntCutCert_sound _ _ _ hvarNonNegOk ρ hgh
    rw [LinExpr.eval_neg, LinExpr.eval_subst] at h
    dsimp only [execLoopStep]
    omega
  have hvarDec : ∀ ρ, (∀ h ∈ f.hints.invariant ++ [f.body.guard], h.eval ρ ≤ 0) →
      f.hints.decreases.eval (execLoopStep f.body ρ) + 1 ≤ f.hints.decreases.eval ρ := by
    intro ρ hgh
    have h := checkIntCutCert_sound _ _ _ hvarDecOk ρ hgh
    rw [LinExpr.eval_add, LinExpr.eval_sub, LinExpr.eval_subst, LinExpr.eval_ofInt] at h
    dsimp only [execLoopStep]
    omega
  have hbounds : ∀ ρ, (∀ h ∈ f.hints.invariant ++ [f.body.guard], h.eval ρ ≤ 0) →
      boundsSafeAt f.body ρ := by
    intro ρ hgh
    have hlo := checkIntCutCert_sound _ _ _ hboundsLoOk ρ hgh
    have hhi := checkIntCutCert_sound _ _ _ hboundsHiOk ρ hgh
    rw [LinExpr.eval_neg] at hlo
    rw [LinExpr.eval_add, LinExpr.eval_sub, LinExpr.eval_ofInt] at hhi
    exact ⟨by omega, by omega⟩
  by_cases hg0 : f.body.guard.eval ρ₀ ≤ 0
  · have hgh0 := guard_hyps_hold f.hints.invariant f.body.guard ρ₀ hinv0 hg0
    have hnn0 := hvarNonNeg ρ₀ hgh0
    have hlt0 := hvarDec ρ₀ hgh0
    let n := (f.hints.decreases.eval ρ₀).toNat
    have hdecLe : f.hints.decreases.eval ρ₀ ≤ Int.ofNat n := by
      have hpos : 0 ≤ f.hints.decreases.eval ρ₀ := by omega
      have hto : Int.ofNat n = f.hints.decreases.eval ρ₀ := Int.toNat_of_nonneg hpos
      omega
    rcases loop_terminates_from_inv f hstep hvarNonNeg hvarDec hbounds n ρ₀ hinv0 hdecLe with
      ⟨steps, ρ_final, hexec, hsafe, hng, hinvF⟩
    have hens : ∀ e ∈ f.contract.ensures, e.eval ρ_final ≤ 0 :=
      checkAllCerts_sound _ _ _ hexitOk ρ_final (exit_hyps_hold f.hints.invariant f.body.guard ρ_final hinvF hng)
    exact ⟨n + 1, steps, ρ_final, hexec, hsafe, hng, hens⟩
  · have hens : ∀ e ∈ f.contract.ensures, e.eval ρ₀ ≤ 0 :=
      checkAllCerts_sound _ _ _ hexitOk ρ₀ (exit_hyps_hold f.hints.invariant f.body.guard ρ₀ hinv0 hg0)
    refine ⟨1, 0, ρ₀, ?_, ?_, hg0, hens⟩
    · simp [eraseHints, execLoopFuel, hg0]
    · simp [eraseHints, allStepsBoundsSafe, hg0]

/-! ## 7. Three Concrete Verified Annotated Loops (Matching Live 1-Turn Repair Loop) -/

/-! ### Loop 1: `stride2_bounded_scan` (Requires Micromega Gomory `divCut`!)
    Variables: `var 0 = i`, `var 1 = n`.
    `requires: i = 0, n ≥ 0` (`i ≤ 0`, `-i ≤ 0`, `-n ≤ 0`)
    `while (2*i ≤ 2*n - 1)` (`2*i - 2*n + 1 ≤ 0`):
      `bounds_check(i, n)`  <-- requires `divCut` by 2 on guard `2*i - 2*n + 1 ≤ 0`!
      `i := i + 1`
    `ensures: i = n` (`i - n ≤ 0`, `n - i ≤ 0`)
    `invariant: 0 ≤ i, i ≤ n` (`-i ≤ 0`, `i - n ≤ 0`)
    `decreases: n - i` -/

def stride2BoundedScanFn : AnnotatedFn :=
  { body :=
      { name := "stride2_bounded_scan"
        numVars := 2
        guard := { coeffs := [2, -2], const := 1 }
        accessIdx := { coeffs := [1, 0], const := 0 }
        bufLen := { coeffs := [0, 1], const := 0 }
        stepUpdates := [{ dstVar := 0, rhs := { coeffs := [1, 0], const := 1 } }]
        execInstrCount := 6 }
    contract :=
      { requires :=
          [ { coeffs := [1, 0], const := 0 }
          , { coeffs := [-1, 0], const := 0 }
          , { coeffs := [0, -1], const := 0 } ]
        ensures :=
          [ { coeffs := [1, -1], const := 0 }
          , { coeffs := [-1, 1], const := 0 } ]
        grades := { maxSteps := 1024, maxStackBytes := 32 } }
    hints :=
      { invariant :=
          [ { coeffs := [-1, 0], const := 0 }
          , { coeffs := [1, -1], const := 0 } ]
        decreases := { coeffs := [-1, 1], const := 0 }
        entryCerts :=
          [ .farkas [0, 1, 0]
          , .farkas [1, 0, 1] ]
        stepCerts :=
          [ .farkas [1, 0, 0]
          , .divCut [0, 0, 1] 2 (.farkas [0, 0, 0, 1]) ]
        variantNonNegCert := .divCut [0, 0, 1] 2 (.farkas [0, 0, 0, 1])
        variantDecreaseCert := .farkas [0, 0, 0]
        boundsLoCert := .farkas [1, 0, 0]
        boundsHiCert := .divCut [0, 0, 1] 2 (.farkas [0, 0, 0, 1])
        exitCerts :=
          [ .farkas [0, 1, 0]
          , .divCut [0, 0, 1] 2 (.farkas [0, 0, 0, 1]) ] } }

theorem stride2_bounded_scan_verified : verifyAnnotatedLoop stride2BoundedScanFn = true := rfl

/-! ### Loop 2: `sum_prefix_loop`
    Variables: `var 0 = i`, `var 1 = n`, `var 2 = acc`.
    `requires: i = 0, acc = 0, n ≥ 0`
    `while (i < n)` (`i - n + 1 ≤ 0`):
      `bounds_check(i, n)`
      `i := i + 1; acc := acc + 1`
    `ensures: acc = n` (`acc - n ≤ 0`, `n - acc ≤ 0`)
    `invariant: 0 ≤ i, i ≤ n, acc - i ≤ 0, i - acc ≤ 0`
    `decreases: n - i` -/

def sumPrefixLoopFn : AnnotatedFn :=
  { body :=
      { name := "sum_prefix_loop"
        numVars := 3
        guard := { coeffs := [1, -1, 0], const := 1 }
        accessIdx := { coeffs := [1, 0, 0], const := 0 }
        bufLen := { coeffs := [0, 1, 0], const := 0 }
        stepUpdates :=
          [ { dstVar := 0, rhs := { coeffs := [1, 0, 0], const := 1 } }
          , { dstVar := 2, rhs := { coeffs := [0, 0, 1], const := 1 } } ]
        execInstrCount := 8 }
    contract :=
      { requires :=
          [ { coeffs := [1, 0, 0], const := 0 }
          , { coeffs := [-1, 0, 0], const := 0 }
          , { coeffs := [0, -1, 0], const := 0 }
          , { coeffs := [0, 0, 1], const := 0 }
          , { coeffs := [0, 0, -1], const := 0 } ]
        ensures :=
          [ { coeffs := [0, -1, 1], const := 0 }
          , { coeffs := [0, 1, -1], const := 0 } ]
        grades := { maxSteps := 2048, maxStackBytes := 48 } }
    hints :=
      { invariant :=
          [ { coeffs := [-1, 0, 0], const := 0 }
          , { coeffs := [1, -1, 0], const := 0 }
          , { coeffs := [-1, 0, 1], const := 0 }
          , { coeffs := [1, 0, -1], const := 0 } ]
        decreases := { coeffs := [-1, 1, 0], const := 0 }
        entryCerts :=
          [ .farkas [0, 1, 0, 0, 0]
          , .farkas [1, 0, 1, 0, 0]
          , .farkas [0, 1, 0, 1, 0]
          , .farkas [1, 0, 0, 0, 1] ]
        stepCerts :=
          [ .farkas [1, 0, 0, 0, 0]
          , .farkas [0, 0, 0, 0, 1]
          , .farkas [0, 0, 1, 0, 0]
          , .farkas [0, 0, 0, 1, 0] ]
        variantNonNegCert := .farkas [0, 0, 0, 0, 1]
        variantDecreaseCert := .farkas [0, 0, 0, 0, 0]
        boundsLoCert := .farkas [1, 0, 0, 0, 0]
        boundsHiCert := .farkas [0, 0, 0, 0, 1]
        exitCerts :=
          [ .farkas [0, 1, 1, 0, 0]
          , .farkas [0, 0, 0, 1, 1] ] } }

theorem sum_prefix_loop_verified : verifyAnnotatedLoop sumPrefixLoopFn = true := rfl

/-! ### Loop 3: `countdown_copy_loop`
    Variables: `var 0 = idx`, `var 1 = rem`, `var 2 = cap`.
    `requires: idx = 0, rem = cap, cap ≥ 0`
    `while (rem ≥ 1)` (`-rem + 1 ≤ 0`):
      `bounds_check(idx, cap)`
      `idx := idx + 1; rem := rem - 1`
    `ensures: idx = cap`
    `invariant: 0 ≤ idx, 0 ≤ rem, idx + rem - cap ≤ 0, cap - idx - rem ≤ 0`
    `decreases: rem` -/

def countdownCopyLoopFn : AnnotatedFn :=
  { body :=
      { name := "countdown_copy_loop"
        numVars := 3
        guard := { coeffs := [0, -1, 0], const := 1 }
        accessIdx := { coeffs := [1, 0, 0], const := 0 }
        bufLen := { coeffs := [0, 0, 1], const := 0 }
        stepUpdates :=
          [ { dstVar := 0, rhs := { coeffs := [1, 0, 0], const := 1 } }
          , { dstVar := 1, rhs := { coeffs := [0, 1, 0], const := -1 } } ]
        execInstrCount := 8 }
    contract :=
      { requires :=
          [ { coeffs := [1, 0, 0], const := 0 }
          , { coeffs := [-1, 0, 0], const := 0 }
          , { coeffs := [0, 1, -1], const := 0 }
          , { coeffs := [0, -1, 1], const := 0 }
          , { coeffs := [0, 0, -1], const := 0 } ]
        ensures :=
          [ { coeffs := [1, 0, -1], const := 0 }
          , { coeffs := [-1, 0, 1], const := 0 } ]
        grades := { maxSteps := 2048, maxStackBytes := 48 } }
    hints :=
      { invariant :=
          [ { coeffs := [-1, 0, 0], const := 0 }
          , { coeffs := [0, -1, 0], const := 0 }
          , { coeffs := [1, 1, -1], const := 0 }
          , { coeffs := [-1, -1, 1], const := 0 } ]
        decreases := { coeffs := [0, 1, 0], const := 0 }
        entryCerts :=
          [ .farkas [0, 1, 0, 0, 0]
          , .farkas [0, 0, 0, 1, 1]
          , .farkas [1, 0, 1, 0, 0]
          , .farkas [0, 1, 0, 1, 0] ]
        stepCerts :=
          [ .farkas [1, 0, 0, 0, 0]
          , .farkas [0, 0, 0, 0, 1]
          , .farkas [0, 0, 1, 0, 0]
          , .farkas [0, 0, 0, 1, 0] ]
        variantNonNegCert := .farkas [0, 0, 0, 0, 1]
        variantDecreaseCert := .farkas [0, 0, 0, 0, 0]
        boundsLoCert := .farkas [1, 0, 0, 0, 0]
        boundsHiCert := .farkas [0, 0, 1, 0, 1]
        exitCerts :=
          [ .farkas [0, 1, 1, 0, 0]
          , .farkas [0, 0, 0, 1, 1] ] } }

theorem countdown_copy_loop_verified : verifyAnnotatedLoop countdownCopyLoopFn = true := rfl

/-! ## 8. Five Fail-Closed Lean Negative Controls -/

/-- Negative Control 1: Lying / non-inductive invariant (`acc = i` dropped, only `0 ≤ i ≤ n` kept)
    cannot discharge `ensures: acc = n` and is rejected fail-closed. -/
def lyingInvariantFn : AnnotatedFn :=
  { sumPrefixLoopFn with
    hints :=
      { sumPrefixLoopFn.hints with
        invariant :=
          [ { coeffs := [-1, 0, 0], const := 0 }
          , { coeffs := [1, -1, 0], const := 0 } ]
        entryCerts := [ .farkas [0, 1, 0, 0, 0], .farkas [1, 0, 1, 0, 0] ]
        stepCerts := [ .farkas [1, 0, 0], .farkas [0, 0, 1] ]
        exitCerts := [ .farkas [0, 1, 0], .farkas [0, 0, 1] ] } }

theorem lying_invariant_rejected : verifyAnnotatedLoop lyingInvariantFn = false := rfl

/-- Negative Control 2: Non-decreasing ranking measure (`decreases := idx`, which increases per step)
    is rejected fail-closed. -/
def nonDecreasingVariantFn : AnnotatedFn :=
  { countdownCopyLoopFn with
    hints :=
      { countdownCopyLoopFn.hints with
        decreases := { coeffs := [1, 0, 0], const := 0 } } }

theorem non_decreasing_variant_rejected : verifyAnnotatedLoop nonDecreasingVariantFn = false := rfl

/-- Negative Control 3: Invalid integer cut (dividing non-divisible `3*x - 5 ≤ 0` by `k = 2`,
    and dividing by non-positive `k = 0`) is rejected fail-closed. -/
theorem invalid_integer_cut_rejected :
    checkIntCutCert [{ coeffs := [3], const := -5 }] { coeffs := [1], const := -1 }
      (.divCut [1] 2 (.farkas [0, 1])) = false ∧
    checkIntCutCert [hyp_2i_le_2n_sub_1] target_i_le_n_sub_1
      (.divCut [1] 0 (.farkas [0, 1])) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 4: Unprovable / tampered postcondition (`ensures: acc = n + 1` or bogus bound
    unsupported by the invariant) is rejected fail-closed. -/
def weakenedEnsuresFn : AnnotatedFn :=
  { sumPrefixLoopFn with
    contract :=
      { sumPrefixLoopFn.contract with
        ensures :=
          [ { coeffs := [0, -1, 1], const := -1 }
          , { coeffs := [0, 1, -1], const := 1 } ] } }

theorem weakened_ensures_rejected : verifyAnnotatedLoop weakenedEnsuresFn = false := rfl

/-- Negative Control 5: Invalid parity cut claiming contradiction on an even constant `2*x = 2*k`
    is rejected fail-closed. -/
theorem bad_parity_cut_rejected :
    checkIntCutCert
      [{ coeffs := [2, -2], const := 0 }, { coeffs := [-2, 2], const := 0 }]
      (LinExpr.ofInt 1)
      (.parityCut [1, 0] [0, 1]) = false := rfl

/-! ## 9. Master Certificate Theorem (Exported for `nanoda_bin` & `leanchecker-paranoid`) -/

theorem noble_hints_cut_master_certificate :
    (∀ hyps target cert, checkIntCutCert hyps target cert = true →
      ∀ ρ, (∀ h ∈ hyps, h.eval ρ ≤ 0) → target.eval ρ ≤ 0) ∧
    (∀ i n : Int, 2 * i ≤ 2 * n - 1 → i ≤ n - 1) ∧
    (∀ weights : List Nat, checkPureFarkas [hyp_2i_le_2n_sub_1] target_i_le_n_sub_1 weights = false) ∧
    (∀ x : Int, 2 * x ≤ 3 → x ≤ 1) ∧
    (∀ e k : Int, 2 * e = 2 * k + 1 → False) ∧
    (∀ x : Int, 2 * x ≤ 3 → 1 ≤ x → x ≤ 1) ∧
    (∀ (f : AnnotatedFn) (h' : HintSidecar) (H : ContractSpec → Nat),
      contractId H { f with hints := h' } = contractId H f ∧
      eraseHints { f with hints := h' } = eraseHints f) ∧
    (∀ (f : AnnotatedFn) (h' : HintSidecar) (ρ : Nat → Int) (fuel : Nat),
      (eraseInstrStream (buildAnnotatedStream f)).length = f.body.execInstrCount ∧
      eraseInstrStream (buildAnnotatedStream { f with hints := h' }) =
        eraseInstrStream (buildAnnotatedStream f) ∧
      execLoopFuel (eraseHints f) ρ fuel = execLoopFuel f.body ρ fuel) ∧
    (∀ (f : AnnotatedFn), verifyAnnotatedLoop f = true →
      ∀ ρ₀, (∀ r ∈ f.contract.requires, r.eval ρ₀ ≤ 0) →
        ∃ fuel steps ρ_final,
          execLoopFuel (eraseHints f) ρ₀ fuel = some (steps, ρ_final) ∧
          allStepsBoundsSafe (eraseHints f) ρ₀ fuel ∧
          ¬ (f.body.guard.eval ρ_final ≤ 0) ∧
          (∀ e ∈ f.contract.ensures, e.eval ρ_final ≤ 0)) ∧
    verifyAnnotatedLoop stride2BoundedScanFn = true ∧
    verifyAnnotatedLoop sumPrefixLoopFn = true ∧
    verifyAnnotatedLoop countdownCopyLoopFn = true ∧
    verifyAnnotatedLoop lyingInvariantFn = false ∧
    verifyAnnotatedLoop nonDecreasingVariantFn = false ∧
    (checkIntCutCert [{ coeffs := [3], const := -5 }] { coeffs := [1], const := -1 }
      (.divCut [1] 2 (.farkas [0, 1])) = false ∧
     checkIntCutCert [hyp_2i_le_2n_sub_1] target_i_le_n_sub_1
      (.divCut [1] 0 (.farkas [0, 1])) = false) ∧
    verifyAnnotatedLoop weakenedEnsuresFn = false ∧
    checkIntCutCert
      [{ coeffs := [2, -2], const := 0 }, { coeffs := [-2, 2], const := 0 }]
      (LinExpr.ofInt 1)
      (.parityCut [1, 0] [0, 1]) = false :=
  ⟨checkIntCutCert_sound,
   integer_cut_solves_rational_gap,
   pure_farkas_cannot_prove_rational_gap,
   gomory_cut_2x_le_3,
   parity_cut_refutes_even_eq_odd,
   case_split_discharges_integer_enum,
   fun f h' H => hint_sidecar_contract_invariant H f h',
   erase_contracts_and_hints_zero_overhead,
   verify_annotated_loop_sound,
   stride2_bounded_scan_verified,
   sum_prefix_loop_verified,
   countdown_copy_loop_verified,
   lying_invariant_rejected,
   non_decreasing_variant_rejected,
   invalid_integer_cut_rejected,
   weakened_ensures_rejected,
   bad_parity_cut_rejected⟩

end NobleHintCutSem
