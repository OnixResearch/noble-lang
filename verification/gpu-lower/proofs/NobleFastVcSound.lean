/-!
# Noble v2.0 Fast-VC Proof-Carrying Certificate Calculus & Universal Soundness

Pure Lean 4.35 formalization (`0 sorry`, `0 axiom`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ [propext, Classical.choice, Quot.sound]`) of Noble's 5-theory
Fast-VC proof-carrying certificate calculus matching
`crates/noble-pcc-elf-core/src/vc_cert_checker_core.rs`:

1. `IntervalBitmask`: 64-bit interval + known-bit abstract domain `(lo, hi, mustZero, mustOne)`
   with no-overflow add, no-underflow sub, bitwise `and`/`or`/`xor`, and constant shifts.
2. `LiaFarkas`: exact linear integer arithmetic Farkas positivity witness with explicit
   non-negative multipliers (`m ≥ 0`), positive rational scale (`scale ≥ 1`), and domain
   parameter (`nonNeg` vs `signed`).
3. `BvCongruence`: 64-bit bitvector congruence / mask-equivalence `(v &&& mask) = val`
   with algebraic preservation across `not`/`and`/`or`/`xor`/`shl`/`shr` and low-bit
   modular wrapping addition.
4. `SliceDisjointFrame`: checked non-overflowing half-open memory slices
   `[base1, base1 + len1) ∩ [base2, base2 + len2) = ∅` plus contained sub-writes, proving
   writes restricted to slice 1 preserve every byte of slice 2.
5. `LoopInvInduct`: inductive loop-invariant triple (`Base + Preservation + Exit`) with
   explicit fuel/variant non-negativity and strict decrease checked via bounded structured
   `LiaFarkas` sub-certificates, proving multi-step postcondition and finite termination
   bound `steps ≤ V(s0) + 1`.

Includes universal soundness theorems for every rule (`checkIntervalBitmask_sound`,
`checkLiaFarkas_sound`, `checkBvCongruence_sound`, `checkSliceDisjointFrame_sound`,
`checkLoopInvInduct_sound`, `checkFastVcCert_sound`, `checkFastVcBundle_sound`) plus
fail-closed negative counterexamples.
-/

set_option autoImplicit false

namespace NobleFastVcSound

-- ============================================================================
-- 0. Shared Pure-Kernel UInt64 / Bit Helpers (Shallow Terms for 8 MiB nanoda)
-- ============================================================================

def u64MaxNat : Nat := UInt64.size - 1

private theorem ui64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem ui64_eq_of_testBit {a b : UInt64}
    (h : ∀ i : Nat, i < 64 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply ui64_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact h i hi
  · have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
    have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
    have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)]

private theorem ui64_testBit_not (x : UInt64) {i : Nat} (hi : i < 64) :
    (~~~x).toNat.testBit i = !(x.toNat.testBit i) := by
  have h1 : (~~~x).toBitVec[i]'hi = !(x.toBitVec[i]'hi) := by
    simp [UInt64.toBitVec_not]
  simpa [BitVec.getElem_eq_testBit_toNat] using h1

private theorem ui64_testBit_and (a b : UInt64) (i : Nat) :
    (a &&& b).toNat.testBit i = (a.toNat.testBit i && b.toNat.testBit i) := by
  rw [UInt64.toNat_and, Nat.testBit_and]

private theorem ui64_testBit_or (a b : UInt64) (i : Nat) :
    (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) := by
  rw [UInt64.toNat_or, Nat.testBit_or]

private theorem ui64_testBit_xor (a b : UInt64) (i : Nat) :
    (a ^^^ b).toNat.testBit i = xor (a.toNat.testBit i) (b.toNat.testBit i) := by
  rw [UInt64.toNat_xor, Nat.testBit_xor]

private theorem ui64_testBit_zero (i : Nat) : (0 : UInt64).toNat.testBit i = false := by
  rw [UInt64.toNat_zero, Nat.zero_testBit]

private theorem ui64_testBit_max {i : Nat} (hi : i < 64) :
    (0xffffffffffffffff : UInt64).toNat.testBit i = true := by
  have hval : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
  rw [hval, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem bv_and_zero_imp_le_not {v mz : UInt64} (h : (v &&& mz) = 0) :
    v.toNat ≤ (~~~mz).toNat := by
  have hv : v = v &&& ~~~mz := by
    apply ui64_eq_of_testBit
    intro i hi
    have h0 := congrArg (fun x : UInt64 => x.toNat.testBit i) h
    rw [ui64_testBit_and, ui64_testBit_zero] at h0
    rw [ui64_testBit_and, ui64_testBit_not mz hi]
    cases hv' : v.toNat.testBit i <;> cases hm' : mz.toNat.testBit i <;> simp_all
  rw [hv]
  exact Nat.and_le_right

private theorem bv_and_eq_imp_le {v mo : UInt64} (h : (v &&& mo) = mo) :
    mo.toNat ≤ v.toNat := by
  have hnat : (v &&& mo).toNat = mo.toNat := congrArg UInt64.toNat h
  rw [← hnat]
  exact Nat.and_le_left

def lowMask64 (bits : Nat) : UInt64 :=
  if bits == 0 then 0
  else if bits ≥ 64 then 0xffffffffffffffff
  else UInt64.ofNat (2 ^ bits - 1)

def shrUpperZeroMask64 (shift : Nat) : UInt64 :=
  if shift == 0 || shift ≥ 64 then 0
  else ~~~((0xffffffffffffffff : UInt64) >>> UInt64.ofNat shift)

private theorem lowMask64_toNat_lt64 {bits : Nat} (hpos : 0 < bits) (hlt : bits < 64) :
    (lowMask64 bits).toNat = 2 ^ bits - 1 := by
  have hne : (bits == 0) = false := beq_false_of_ne (by omega)
  have hnge : ¬(bits ≥ 64) := by omega
  have hval : lowMask64 bits = UInt64.ofNat (2 ^ bits - 1) := by
    unfold lowMask64
    simp [hne, hnge]
  rw [hval]
  have hbound : 2 ^ bits - 1 < UInt64.size := by
    have hpow : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have hsize : UInt64.size = 2 ^ 64 := by decide
    omega
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbound]

private theorem lowMask64_testBit {bits i : Nat} (hpos : 0 < bits) (hlt : bits < 64) :
    (lowMask64 bits).toNat.testBit i = decide (i < bits) := by
  rw [lowMask64_toNat_lt64 hpos hlt, Nat.testBit_two_pow_sub_one]

private theorem ui64_ofNat_lt64 {s : Nat} (hs : s < 64) : (UInt64.ofNat s).toNat = s := by
  have hbound : s < UInt64.size := by
    have hsize : UInt64.size = 2 ^ 64 := by decide
    omega
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbound]

private theorem ui64_testBit_shr (x : UInt64) {s : Nat} (hs : s < 64) (i : Nat) :
    (x >>> UInt64.ofNat s).toNat.testBit i = x.toNat.testBit (s + i) := by
  have hsm : (UInt64.ofNat s).toNat % 64 = s := by
    rw [ui64_ofNat_lt64 hs, Nat.mod_eq_of_lt hs]
  rw [UInt64.toNat_shiftRight, hsm, Nat.testBit_shiftRight]

private theorem ui64_testBit_shl (x : UInt64) {s i : Nat} (hs : s < 64) (hi : i < 64) :
    (x <<< UInt64.ofNat s).toNat.testBit i = (decide (s ≤ i) && x.toNat.testBit (i - s)) := by
  have hsm : (UInt64.ofNat s).toNat % 64 = s := by
    rw [ui64_ofNat_lt64 hs, Nat.mod_eq_of_lt hs]
  rw [UInt64.toNat_shiftLeft, hsm, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]

private theorem shrUpperZeroMask64_testBit {s i : Nat} (hpos : 0 < s) (hs : s < 64) (hi : i < 64) :
    (shrUpperZeroMask64 s).toNat.testBit i = decide (64 ≤ s + i) := by
  have hif : shrUpperZeroMask64 s = ~~~((0xffffffffffffffff : UInt64) >>> UInt64.ofNat s) := by
    unfold shrUpperZeroMask64
    have h1 : (s == 0) = false := beq_false_of_ne (by omega)
    have h2 : decide (s ≥ 64) = false := decide_eq_false (by omega)
    simp [h1, h2]
  rw [hif, ui64_testBit_not _ hi, ui64_testBit_shr _ hs i]
  by_cases hlt : s + i < 64
  · rw [ui64_testBit_max hlt]
    have hnd : decide (64 ≤ s + i) = false := decide_eq_false (by omega)
    simp [hnd]
  · have hge : 64 ≤ s + i := by omega
    have hmax : (0xffffffffffffffff : UInt64).toNat < 2 ^ (s + i) := by
      have h1 : (0xffffffffffffffff : UInt64).toNat < 2 ^ 64 := (0xffffffffffffffff : UInt64).toNat_lt_size
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
    rw [Nat.testBit_lt_two_pow hmax, decide_eq_true hge]
    rfl

private theorem list_lt_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

private theorem list_getElem_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs[i]'(list_lt_of_getElem?_some h) = x := by
  have hlt := list_lt_of_getElem?_some h
  rw [List.getElem?_eq_getElem hlt] at h
  exact Option.some.inj h

-- ============================================================================
-- 1. Theory 1: Interval & Bitmask Range Proofs (`IntervalBitmask`)
-- ============================================================================

structure RangeFact where
  lo : UInt64
  hi : UInt64
  mustZero : UInt64
  mustOne : UInt64
  deriving DecidableEq, Repr

inductive RangeExpr where
  | var (varIdx : Nat)
  | const (value : UInt64)
  | add (lhs rhs : Nat)
  | sub (lhs rhs : Nat)
  | bitAnd (lhs rhs : Nat)
  | bitOr (lhs rhs : Nat)
  | bitXor (lhs rhs : Nat)
  | shrConst (arg shift : Nat)
  | shlConst (arg shift : Nat)
  deriving DecidableEq, Repr

structure RangeHyp where
  varIdx : Nat
  fact : RangeFact
  deriving DecidableEq, Repr

inductive RangeStepRule where
  | hyp (hypIdx : Nat)
  | constVal
  | weaken (prevStep : Nat)
  | addNoOverflow (lhsStep rhsStep alignBits : Nat)
  | subNoUnderflow (lhsStep rhsStep : Nat)
  | bitAndRule (lhsStep rhsStep : Nat)
  | bitOrRule (lhsStep rhsStep : Nat)
  | bitXorRule (lhsStep rhsStep : Nat)
  | shrConstRule (argStep : Nat)
  | shlConstRule (argStep : Nat)
  deriving DecidableEq, Repr

structure RangeProofStep where
  exprId : Nat
  fact : RangeFact
  rule : RangeStepRule
  deriving DecidableEq, Repr

structure IntervalBitmaskCert where
  numVars : Nat
  exprs : List RangeExpr
  hyps : List RangeHyp
  goalExprId : Nat
  goalFact : RangeFact
  steps : List RangeProofStep
  deriving DecidableEq, Repr

def rangeFactWf (f : RangeFact) : Bool :=
  decide (f.lo.toNat ≤ f.hi.toNat) && ((f.mustZero &&& f.mustOne) == 0)

def rangeFactImplies (strong weak : RangeFact) : Bool :=
  decide (weak.lo.toNat ≤ strong.lo.toNat) &&
  decide (strong.hi.toNat ≤ weak.hi.toNat) &&
  ((weak.mustZero &&& strong.mustZero) == weak.mustZero) &&
  ((weak.mustOne &&& strong.mustOne) == weak.mustOne)

def satisfiesRange (v : UInt64) (f : RangeFact) : Prop :=
  f.lo.toNat ≤ v.toNat ∧ v.toNat ≤ f.hi.toNat ∧ (v &&& f.mustZero) = 0 ∧ (v &&& f.mustOne) = f.mustOne

def evalRangeExprAux : List RangeExpr → List UInt64 → Nat → Nat → UInt64
  | _, _, 0, _ => 0
  | exprs, env, fuel + 1, eid =>
    match exprs[eid]? with
    | none => 0
    | some (.var idx) => env.getD idx 0
    | some (.const c) => c
    | some (.add l r) => evalRangeExprAux exprs env fuel l + evalRangeExprAux exprs env fuel r
    | some (.sub l r) => evalRangeExprAux exprs env fuel l - evalRangeExprAux exprs env fuel r
    | some (.bitAnd l r) => evalRangeExprAux exprs env fuel l &&& evalRangeExprAux exprs env fuel r
    | some (.bitOr l r) => evalRangeExprAux exprs env fuel l ||| evalRangeExprAux exprs env fuel r
    | some (.bitXor l r) => evalRangeExprAux exprs env fuel l ^^^ evalRangeExprAux exprs env fuel r
    | some (.shrConst a s) => evalRangeExprAux exprs env fuel a >>> UInt64.ofNat s
    | some (.shlConst a s) => evalRangeExprAux exprs env fuel a <<< UInt64.ofNat s

def evalRangeExpr (exprs : List RangeExpr) (env : List UInt64) (eid : Nat) : UInt64 :=
  evalRangeExprAux exprs env (eid + 1) eid

def rangeExprWfAt (numVars : Nat) (i : Nat) : RangeExpr → Bool
  | .var v => decide (v < numVars)
  | .const _ => true
  | .add l r | .sub l r | .bitAnd l r | .bitOr l r | .bitXor l r => decide (l < i ∧ r < i)
  | .shrConst a s | .shlConst a s => decide (a < i ∧ s < 64)

def checkRangeExprsWfGo (numVars : Nat) (idx : Nat) : List RangeExpr → Bool
  | [] => true
  | e :: rest => rangeExprWfAt numVars idx e && checkRangeExprsWfGo numVars (idx + 1) rest

def checkRangeExprsWf (numVars : Nat) (exprs : List RangeExpr) : Bool :=
  checkRangeExprsWfGo numVars 0 exprs

def rangeHypsHold (numVars : Nat) (hyps : List RangeHyp) (env : List UInt64) : Prop :=
  env.length = numVars ∧
  ∀ h, h ∈ hyps → h.varIdx < env.length ∧ satisfiesRange (env.getD h.varIdx 0) h.fact

def checkRangeStep (cert : IntervalBitmaskCert) (si : Nat) (step : RangeProofStep) : Bool :=
  if !(decide (step.exprId < cert.exprs.length) && rangeFactWf step.fact) then
    false
  else
    match cert.exprs[step.exprId]?, step.rule with
    | some (.var v), .hyp hIdx =>
      match cert.hyps[hIdx]? with
      | some h => decide (h.varIdx = v) && rangeFactImplies h.fact step.fact
      | none => false
    | some (.const c), .constVal =>
      rangeFactImplies { lo := c, hi := c, mustZero := ~~~c, mustOne := c } step.fact
    | some _, .weaken prevStep =>
      if decide (prevStep < si) then
        match cert.steps[prevStep]? with
        | some prev => decide (prev.exprId = step.exprId) && rangeFactImplies prev.fact step.fact
        | none => false
      else false
    | some (.add l r), .addNoOverflow ls rs alignBits =>
      if decide (ls < si ∧ rs < si ∧ alignBits < 64) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          let amask := lowMask64 alignBits
          decide (pl.exprId = l ∧ pr.exprId = r) &&
          decide (pl.fact.hi.toNat + pr.fact.hi.toNat < UInt64.size) &&
          decide (pl.fact.lo.toNat + pr.fact.lo.toNat < UInt64.size) &&
          ((pl.fact.mustZero &&& amask) == amask) &&
          ((pr.fact.mustZero &&& amask) == amask) &&
          rangeFactImplies
            { lo := pl.fact.lo + pr.fact.lo
              hi := pl.fact.hi + pr.fact.hi
              mustZero := amask
              mustOne := 0 }
            step.fact
        | _, _ => false
      else false
    | some (.sub l r), .subNoUnderflow ls rs =>
      if decide (ls < si ∧ rs < si) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          decide (pl.exprId = l ∧ pr.exprId = r ∧ pr.fact.hi.toNat ≤ pl.fact.lo.toNat) &&
          rangeFactImplies
            { lo := pl.fact.lo - pr.fact.hi
              hi := pl.fact.hi - pr.fact.lo
              mustZero := 0
              mustOne := 0 }
            step.fact
        | _, _ => false
      else false
    | some (.bitAnd l r), .bitAndRule ls rs =>
      if decide (ls < si ∧ rs < si) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          let mz := pl.fact.mustZero ||| pr.fact.mustZero
          let mo := pl.fact.mustOne &&& pr.fact.mustOne
          let m1 := if pl.fact.hi.toNat ≤ pr.fact.hi.toNat then pl.fact.hi else pr.fact.hi
          let cap := ~~~mz
          let hi := if m1.toNat ≤ cap.toNat then m1 else cap
          decide (pl.exprId = l ∧ pr.exprId = r) &&
          rangeFactImplies { lo := mo, hi := hi, mustZero := mz, mustOne := mo } step.fact
        | _, _ => false
      else false
    | some (.bitOr l r), .bitOrRule ls rs =>
      if decide (ls < si ∧ rs < si) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          let mz := pl.fact.mustZero &&& pr.fact.mustZero
          let mo := pl.fact.mustOne ||| pr.fact.mustOne
          let m1 := if pl.fact.lo.toNat ≥ pr.fact.lo.toNat then pl.fact.lo else pr.fact.lo
          let lo := if m1.toNat ≥ mo.toNat then m1 else mo
          decide (pl.exprId = l ∧ pr.exprId = r) &&
          rangeFactImplies { lo := lo, hi := ~~~mz, mustZero := mz, mustOne := mo } step.fact
        | _, _ => false
      else false
    | some (.bitXor l r), .bitXorRule ls rs =>
      if decide (ls < si ∧ rs < si) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          let mz := (pl.fact.mustZero &&& pr.fact.mustZero) ||| (pl.fact.mustOne &&& pr.fact.mustOne)
          let mo := (pl.fact.mustZero &&& pr.fact.mustOne) ||| (pl.fact.mustOne &&& pr.fact.mustZero)
          decide (pl.exprId = l ∧ pr.exprId = r) &&
          rangeFactImplies { lo := mo, hi := ~~~mz, mustZero := mz, mustOne := mo } step.fact
        | _, _ => false
      else false
    | some (.shrConst a s), .shrConstRule aStep =>
      if decide (aStep < si ∧ s < 64) then
        match cert.steps[aStep]? with
        | some pa =>
          let su := UInt64.ofNat s
          let derived : RangeFact :=
            { lo := pa.fact.lo >>> su
              hi := pa.fact.hi >>> su
              mustZero := (pa.fact.mustZero >>> su) ||| shrUpperZeroMask64 s
              mustOne := pa.fact.mustOne >>> su }
          decide (pa.exprId = a) && rangeFactImplies derived step.fact
        | none => false
      else false
    | some (.shlConst a s), .shlConstRule aStep =>
      if decide (aStep < si ∧ s < 64) then
        match cert.steps[aStep]? with
        | some pa =>
          let su := UInt64.ofNat s
          let maxOk := decide (pa.fact.hi.toNat * 2 ^ s < UInt64.size)
          let derived : RangeFact :=
            { lo := pa.fact.lo <<< su
              hi := pa.fact.hi <<< su
              mustZero := (pa.fact.mustZero <<< su) ||| lowMask64 s
              mustOne := pa.fact.mustOne <<< su }
          decide (pa.exprId = a) && maxOk && rangeFactImplies derived step.fact
        | none => false
      else false
    | _, _ => false

def checkRangeStepsGo (cert : IntervalBitmaskCert) (si : Nat) : List RangeProofStep → Bool
  | [] => true
  | st :: rest => checkRangeStep cert si st && checkRangeStepsGo cert (si + 1) rest

def checkIntervalBitmask (cert : IntervalBitmaskCert) : Bool :=
  !cert.exprs.isEmpty &&
  !cert.steps.isEmpty &&
  decide (cert.goalExprId < cert.exprs.length) &&
  rangeFactWf cert.goalFact &&
  checkRangeExprsWf cert.numVars cert.exprs &&
  checkRangeStepsGo cert 0 cert.steps &&
  match cert.steps.getLast? with
  | some last => decide (last.exprId = cert.goalExprId) && rangeFactImplies last.fact cert.goalFact
  | none => false

private theorem checkRangeExprsWf_sound {numVars start : Nat} {es : List RangeExpr}
    (h : checkRangeExprsWfGo numVars start es = true) :
    ∀ k (hk : k < es.length), rangeExprWfAt numVars (start + k) es[k] = true := by
  induction es generalizing start with
  | nil => intro k hk; simp at hk
  | cons e rest ih =>
    simp only [checkRangeExprsWfGo, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have := ih h.2 k' hk'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem evalRangeExprAux_fuel_eq {numVars : Nat} {exprs : List RangeExpr} {env : List UInt64}
    (hwf : checkRangeExprsWf numVars exprs = true) :
    ∀ n eid, eid < n → ∀ f1 f2, eid < f1 → eid < f2 →
      evalRangeExprAux exprs env f1 eid = evalRangeExprAux exprs env f2 eid := by
  have hall : ∀ k (hk : k < exprs.length), rangeExprWfAt numVars k exprs[k] = true := by
    intro k hk; simpa using checkRangeExprsWf_sound hwf k hk
  intro n
  induction n with
  | zero => intro eid h; omega
  | succ k ih =>
    intro eid heid f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        cases hget : exprs[eid]? with
        | none => simp [evalRangeExprAux, hget]
        | some e =>
          have hlen : eid < exprs.length := list_lt_of_getElem?_some hget
          have heq : exprs[eid] = e := list_getElem_of_getElem?_some hget
          have hwe : rangeExprWfAt numVars eid e = true := by rw [← heq]; exact hall eid hlen
          cases e with
          | var v => simp [evalRangeExprAux, hget]
          | const c => simp [evalRangeExprAux, hget]
          | add l r =>
            simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalRangeExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega),
                ih r (by omega) f1' f2' (by omega) (by omega)]
          | sub l r =>
            simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalRangeExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega),
                ih r (by omega) f1' f2' (by omega) (by omega)]
          | bitAnd l r =>
            simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalRangeExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega),
                ih r (by omega) f1' f2' (by omega) (by omega)]
          | bitOr l r =>
            simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalRangeExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega),
                ih r (by omega) f1' f2' (by omega) (by omega)]
          | bitXor l r =>
            simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalRangeExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega),
                ih r (by omega) f1' f2' (by omega) (by omega)]
          | shrConst a s =>
            simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalRangeExprAux, hget]
            rw [ih a (by omega) f1' f2' (by omega) (by omega)]
          | shlConst a s =>
            simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalRangeExprAux, hget]
            rw [ih a (by omega) f1' f2' (by omega) (by omega)]

private theorem evalRangeExpr_unfold {numVars : Nat} {exprs : List RangeExpr} {env : List UInt64}
    (hwf : checkRangeExprsWf numVars exprs = true) {eid : Nat} {e : RangeExpr}
    (hget : exprs[eid]? = some e) :
    evalRangeExpr exprs env eid =
      match e with
      | .var idx => env.getD idx 0
      | .const c => c
      | .add l r => evalRangeExpr exprs env l + evalRangeExpr exprs env r
      | .sub l r => evalRangeExpr exprs env l - evalRangeExpr exprs env r
      | .bitAnd l r => evalRangeExpr exprs env l &&& evalRangeExpr exprs env r
      | .bitOr l r => evalRangeExpr exprs env l ||| evalRangeExpr exprs env r
      | .bitXor l r => evalRangeExpr exprs env l ^^^ evalRangeExpr exprs env r
      | .shrConst a s => evalRangeExpr exprs env a >>> UInt64.ofNat s
      | .shlConst a s => evalRangeExpr exprs env a <<< UInt64.ofNat s := by
  have hlen : eid < exprs.length := list_lt_of_getElem?_some hget
  have heq : exprs[eid] = e := list_getElem_of_getElem?_some hget
  have hwe : rangeExprWfAt numVars eid e = true := by
    rw [← heq]; simpa using checkRangeExprsWf_sound hwf eid hlen
  conv => lhs; unfold evalRangeExpr
  cases e with
  | var idx => simp [evalRangeExprAux, hget]
  | const c => simp [evalRangeExprAux, hget]
  | add l r =>
    simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalRangeExprAux, hget]
    rw [evalRangeExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalRangeExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl
  | sub l r =>
    simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalRangeExprAux, hget]
    rw [evalRangeExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalRangeExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl
  | bitAnd l r =>
    simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalRangeExprAux, hget]
    rw [evalRangeExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalRangeExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl
  | bitOr l r =>
    simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalRangeExprAux, hget]
    rw [evalRangeExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalRangeExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl
  | bitXor l r =>
    simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalRangeExprAux, hget]
    rw [evalRangeExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalRangeExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl
  | shrConst a s =>
    simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalRangeExprAux, hget]
    rw [evalRangeExprAux_fuel_eq hwf (a + 1) a (by omega) eid (a + 1) hwe.1 (by omega)]
    rfl
  | shlConst a s =>
    simp only [rangeExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalRangeExprAux, hget]
    rw [evalRangeExprAux_fuel_eq hwf (a + 1) a (by omega) eid (a + 1) hwe.1 (by omega)]
    rfl

private theorem satisfiesRange_weaken {v : UInt64} {strong weak : RangeFact}
    (hs : satisfiesRange v strong) (himp : rangeFactImplies strong weak = true) :
    satisfiesRange v weak := by
  simp only [rangeFactImplies, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at himp
  rcases himp with ⟨⟨⟨hlo, hhi⟩, hmz⟩, hmo⟩
  rcases hs with ⟨h1, h2, h3, h4⟩
  refine ⟨Nat.le_trans hlo h1, Nat.le_trans h2 hhi, ?_, ?_⟩
  · apply ui64_eq_of_testBit
    intro i _
    have hb3 := congrArg (fun x : UInt64 => x.toNat.testBit i) h3
    have hbmz := congrArg (fun x : UInt64 => x.toNat.testBit i) hmz
    rw [ui64_testBit_and, ui64_testBit_zero] at hb3 ⊢
    rw [ui64_testBit_and] at hbmz
    cases hv' : v.toNat.testBit i <;> cases h1' : strong.mustZero.toNat.testBit i <;>
      cases h2' : weak.mustZero.toNat.testBit i <;> simp_all
  · apply ui64_eq_of_testBit
    intro i _
    have hb4 := congrArg (fun x : UInt64 => x.toNat.testBit i) h4
    have hbmo := congrArg (fun x : UInt64 => x.toNat.testBit i) hmo
    rw [ui64_testBit_and] at hb4 hbmo ⊢
    cases hv' : v.toNat.testBit i <;> cases h1' : strong.mustOne.toNat.testBit i <;>
      cases h2' : weak.mustOne.toNat.testBit i <;> simp_all

private theorem satisfiesRange_const (c : UInt64) :
    satisfiesRange c { lo := c, hi := c, mustZero := ~~~c, mustOne := c } := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩
  · apply ui64_eq_of_testBit; intro i hi
    rw [ui64_testBit_and, ui64_testBit_not c hi, ui64_testBit_zero]
    cases c.toNat.testBit i <;> rfl
  · apply ui64_eq_of_testBit; intro i _
    rw [ui64_testBit_and]; cases c.toNat.testBit i <;> rfl

private theorem satisfiesRange_add {a b : UInt64} {fa fb : RangeFact} {alignBits : Nat}
    (ha : satisfiesRange a fa) (hb : satisfiesRange b fb)
    (hhi : fa.hi.toNat + fb.hi.toNat < UInt64.size)
    (hlo : fa.lo.toNat + fb.lo.toNat < UInt64.size)
    (hab : alignBits < 64)
    (hmza : (fa.mustZero &&& lowMask64 alignBits) = lowMask64 alignBits)
    (hmzb : (fb.mustZero &&& lowMask64 alignBits) = lowMask64 alignBits) :
    satisfiesRange (a + b)
      { lo := fa.lo + fb.lo, hi := fa.hi + fb.hi, mustZero := lowMask64 alignBits, mustOne := 0 } := by
  rcases ha with ⟨ha1, ha2, ha3, _⟩
  rcases hb with ⟨hb1, hb2, hb3, _⟩
  have hsum_lt : a.toNat + b.toNat < UInt64.size := by omega
  have hsum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum_lt]
  have hlo_eq : (fa.lo + fb.lo).toNat = fa.lo.toNat + fb.lo.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlo]
  have hhi_eq : (fa.hi + fb.hi).toNat = fa.hi.toNat + fb.hi.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hhi]
  dsimp only [satisfiesRange]
  refine ⟨by omega, by omega, ?_, by apply ui64_eq_of_toNat; simp⟩
  by_cases h0 : alignBits = 0
  · subst h0
    apply ui64_eq_of_toNat; simp [lowMask64]
  · have hpos : 0 < alignBits := Nat.pos_of_ne_zero h0
    have ha_am : (a &&& lowMask64 alignBits) = 0 := by
      apply ui64_eq_of_testBit; intro i _
      have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
      have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hmza
      rw [ui64_testBit_and, ui64_testBit_zero] at h1 ⊢
      rw [ui64_testBit_and] at h2
      cases ha' : a.toNat.testBit i <;> cases hm' : fa.mustZero.toNat.testBit i <;>
        cases hl' : (lowMask64 alignBits).toNat.testBit i <;> simp_all
    have hb_am : (b &&& lowMask64 alignBits) = 0 := by
      apply ui64_eq_of_testBit; intro i _
      have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
      have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hmzb
      rw [ui64_testBit_and, ui64_testBit_zero] at h1 ⊢
      rw [ui64_testBit_and] at h2
      cases hb' : b.toNat.testBit i <;> cases hm' : fb.mustZero.toNat.testBit i <;>
        cases hl' : (lowMask64 alignBits).toNat.testBit i <;> simp_all
    have hmask : (lowMask64 alignBits).toNat = 2 ^ alignBits - 1 := lowMask64_toNat_lt64 hpos hab
    have ha_mod : a.toNat % 2 ^ alignBits = 0 := by
      have h0' := congrArg UInt64.toNat ha_am
      rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod] at h0'
      exact h0'
    have hb_mod : b.toNat % 2 ^ alignBits = 0 := by
      have h0' := congrArg UInt64.toNat hb_am
      rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod] at h0'
      exact h0'
    apply ui64_eq_of_toNat
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hsum, Nat.add_mod, ha_mod, hb_mod]
    simp

private theorem satisfiesRange_sub {a b : UInt64} {fa fb : RangeFact}
    (ha : satisfiesRange a fa) (hb : satisfiesRange b fb) (hge : fb.hi.toNat ≤ fa.lo.toNat) :
    satisfiesRange (a - b)
      { lo := fa.lo - fb.hi, hi := fa.hi - fb.lo, mustZero := 0, mustOne := 0 } := by
  rcases ha with ⟨ha1, ha2, _, _⟩
  rcases hb with ⟨hb1, hb2, _, _⟩
  have hle_ab : b ≤ a := UInt64.le_iff_toNat_le.mpr (by omega)
  have hle_lo : fb.hi ≤ fa.lo := UInt64.le_iff_toNat_le.mpr hge
  have hle_hi : fb.lo ≤ fa.hi := UInt64.le_iff_toNat_le.mpr (by omega)
  have hsub : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le a b hle_ab
  have hlo : (fa.lo - fb.hi).toNat = fa.lo.toNat - fb.hi.toNat := UInt64.toNat_sub_of_le _ _ hle_lo
  have hhi : (fa.hi - fb.lo).toNat = fa.hi.toNat - fb.lo.toNat := UInt64.toNat_sub_of_le _ _ hle_hi
  dsimp only [satisfiesRange]
  refine ⟨by omega, by omega, by apply ui64_eq_of_toNat; simp, by apply ui64_eq_of_toNat; simp⟩

private theorem satisfiesRange_bitand {a b : UInt64} {fa fb : RangeFact}
    (ha : satisfiesRange a fa) (hb : satisfiesRange b fb) :
    let mz := fa.mustZero ||| fb.mustZero
    let mo := fa.mustOne &&& fb.mustOne
    let m1 := if fa.hi.toNat ≤ fb.hi.toNat then fa.hi else fb.hi
    let cap := ~~~mz
    let hi := if m1.toNat ≤ cap.toNat then m1 else cap
    satisfiesRange (a &&& b) { lo := mo, hi := hi, mustZero := mz, mustOne := mo } := by
  dsimp only
  rcases ha with ⟨_, ha2, ha3, ha4⟩
  rcases hb with ⟨_, hb2, hb3, hb4⟩
  have hmz : ((a &&& b) &&& (fa.mustZero ||| fb.mustZero)) = 0 := by
    apply ui64_eq_of_testBit; intro i _
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
    have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
    rw [ui64_testBit_and, ui64_testBit_zero] at h1 h2
    rw [ui64_testBit_and, ui64_testBit_and, ui64_testBit_or, ui64_testBit_zero]
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
      cases hm1 : fa.mustZero.toNat.testBit i <;> cases hm2 : fb.mustZero.toNat.testBit i <;> simp_all
  have hmo : ((a &&& b) &&& (fa.mustOne &&& fb.mustOne)) = (fa.mustOne &&& fb.mustOne) := by
    apply ui64_eq_of_testBit; intro i _
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha4
    have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb4
    rw [ui64_testBit_and] at h1 h2
    rw [ui64_testBit_and, ui64_testBit_and, ui64_testBit_and]
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
      cases hm1 : fa.mustOne.toNat.testBit i <;> cases hm2 : fb.mustOne.toNat.testBit i <;> simp_all
  have hle_a : (a &&& b).toNat ≤ fa.hi.toNat := Nat.le_trans Nat.and_le_left ha2
  have hle_b : (a &&& b).toNat ≤ fb.hi.toNat := Nat.le_trans Nat.and_le_right hb2
  have hle_cap : (a &&& b).toNat ≤ (~~~(fa.mustZero ||| fb.mustZero)).toNat := bv_and_zero_imp_le_not hmz
  refine ⟨bv_and_eq_imp_le hmo, ?_, hmz, hmo⟩
  split <;> split <;> omega

private theorem satisfiesRange_bitor {a b : UInt64} {fa fb : RangeFact}
    (ha : satisfiesRange a fa) (hb : satisfiesRange b fb) :
    let mz := fa.mustZero &&& fb.mustZero
    let mo := fa.mustOne ||| fb.mustOne
    let m1 := if fa.lo.toNat ≥ fb.lo.toNat then fa.lo else fb.lo
    let lo := if m1.toNat ≥ mo.toNat then m1 else mo
    satisfiesRange (a ||| b) { lo := lo, hi := ~~~mz, mustZero := mz, mustOne := mo } := by
  dsimp only
  rcases ha with ⟨ha1, _, ha3, ha4⟩
  rcases hb with ⟨hb1, _, hb3, hb4⟩
  have hmz : ((a ||| b) &&& (fa.mustZero &&& fb.mustZero)) = 0 := by
    apply ui64_eq_of_testBit; intro i _
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
    have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
    rw [ui64_testBit_and, ui64_testBit_zero] at h1 h2
    rw [ui64_testBit_and, ui64_testBit_or, ui64_testBit_and, ui64_testBit_zero]
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
      cases hm1 : fa.mustZero.toNat.testBit i <;> cases hm2 : fb.mustZero.toNat.testBit i <;> simp_all
  have hmo : ((a ||| b) &&& (fa.mustOne ||| fb.mustOne)) = (fa.mustOne ||| fb.mustOne) := by
    apply ui64_eq_of_testBit; intro i _
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha4
    have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb4
    rw [ui64_testBit_and] at h1 h2
    rw [ui64_testBit_and, ui64_testBit_or, ui64_testBit_or]
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
      cases hm1 : fa.mustOne.toNat.testBit i <;> cases hm2 : fb.mustOne.toNat.testBit i <;> simp_all
  have hge_a : fa.lo.toNat ≤ (a ||| b).toNat := Nat.le_trans ha1 Nat.left_le_or
  have hge_b : fb.lo.toNat ≤ (a ||| b).toNat := Nat.le_trans hb1 Nat.right_le_or
  have hge_mo : (fa.mustOne ||| fb.mustOne).toNat ≤ (a ||| b).toNat := bv_and_eq_imp_le hmo
  refine ⟨?_, bv_and_zero_imp_le_not hmz, hmz, hmo⟩
  split <;> split <;> omega

private theorem satisfiesRange_bitxor {a b : UInt64} {fa fb : RangeFact}
    (ha : satisfiesRange a fa) (hb : satisfiesRange b fb) :
    let mz := (fa.mustZero &&& fb.mustZero) ||| (fa.mustOne &&& fb.mustOne)
    let mo := (fa.mustZero &&& fb.mustOne) ||| (fa.mustOne &&& fb.mustZero)
    satisfiesRange (a ^^^ b) { lo := mo, hi := ~~~mz, mustZero := mz, mustOne := mo } := by
  dsimp only
  rcases ha with ⟨_, _, ha3, ha4⟩
  rcases hb with ⟨_, _, hb3, hb4⟩
  have hmz : ((a ^^^ b) &&& ((fa.mustZero &&& fb.mustZero) ||| (fa.mustOne &&& fb.mustOne))) = 0 := by
    apply ui64_eq_of_testBit; intro i _
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
    have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
    have h3 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha4
    have h4 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb4
    simp only [ui64_testBit_and, ui64_testBit_or, ui64_testBit_xor, ui64_testBit_zero] at h1 h2 h3 h4 ⊢
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
      cases hm1 : fa.mustZero.toNat.testBit i <;> cases hm2 : fb.mustZero.toNat.testBit i <;>
      cases ho1 : fa.mustOne.toNat.testBit i <;> cases ho2 : fb.mustOne.toNat.testBit i <;> simp_all
  have hmo : ((a ^^^ b) &&& ((fa.mustZero &&& fb.mustOne) ||| (fa.mustOne &&& fb.mustZero)))
      = ((fa.mustZero &&& fb.mustOne) ||| (fa.mustOne &&& fb.mustZero)) := by
    apply ui64_eq_of_testBit; intro i _
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
    have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb3
    have h3 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha4
    have h4 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb4
    simp only [ui64_testBit_and, ui64_testBit_or, ui64_testBit_xor, ui64_testBit_zero] at h1 h2 h3 h4 ⊢
    cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
      cases hm1 : fa.mustZero.toNat.testBit i <;> cases hm2 : fb.mustZero.toNat.testBit i <;>
      cases ho1 : fa.mustOne.toNat.testBit i <;> cases ho2 : fb.mustOne.toNat.testBit i <;> simp_all
  exact ⟨bv_and_eq_imp_le hmo, bv_and_zero_imp_le_not hmz, hmz, hmo⟩

private theorem satisfiesRange_shr {a : UInt64} {fa : RangeFact} {s : Nat}
    (ha : satisfiesRange a fa) (hs : s < 64) :
    let su := UInt64.ofNat s
    satisfiesRange (a >>> su)
      { lo := fa.lo >>> su
        hi := fa.hi >>> su
        mustZero := (fa.mustZero >>> su) ||| shrUpperZeroMask64 s
        mustOne := fa.mustOne >>> su } := by
  dsimp only
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  have hsm : (UInt64.ofNat s).toNat % 64 = s := by rw [ui64_ofNat_lt64 hs, Nat.mod_eq_of_lt hs]
  have hshr_nat : ∀ x : UInt64, (x >>> UInt64.ofNat s).toNat = x.toNat / 2 ^ s := by
    intro x; rw [UInt64.toNat_shiftRight, hsm, Nat.shiftRight_eq_div_pow]
  refine ⟨by rw [hshr_nat, hshr_nat]; exact Nat.div_le_div_right ha1,
          by rw [hshr_nat, hshr_nat]; exact Nat.div_le_div_right ha2, ?_, ?_⟩
  · apply ui64_eq_of_testBit; intro i hi
    rw [ui64_testBit_and, ui64_testBit_or, ui64_testBit_shr a hs i, ui64_testBit_shr fa.mustZero hs i,
        ui64_testBit_zero]
    by_cases h0 : s = 0
    · subst h0
      have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
      rw [ui64_testBit_and, ui64_testBit_zero] at h1
      simp [shrUpperZeroMask64, h1]
    · have hpos : 0 < s := Nat.pos_of_ne_zero h0
      rw [shrUpperZeroMask64_testBit hpos hs hi]
      by_cases hlt : s + i < 64
      · have hnd : decide (64 ≤ s + i) = false := decide_eq_false (by omega)
        have h1 := congrArg (fun x : UInt64 => x.toNat.testBit (s + i)) ha3
        rw [ui64_testBit_and, ui64_testBit_zero] at h1
        simp [hnd, h1]
      · have ha_f : a.toNat.testBit (s + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt_size
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ s + i)))
        simp [ha_f]
  · apply ui64_eq_of_testBit; intro i _
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit (s + i)) ha4
    rw [ui64_testBit_and] at h1
    rw [ui64_testBit_and, ui64_testBit_shr a hs i, ui64_testBit_shr fa.mustOne hs i]
    exact h1

private theorem satisfiesRange_shl {a : UInt64} {fa : RangeFact} {s : Nat}
    (ha : satisfiesRange a fa) (hs : s < 64) (hnoovf : fa.hi.toNat * 2 ^ s < UInt64.size) :
    let su := UInt64.ofNat s
    satisfiesRange (a <<< su)
      { lo := fa.lo <<< su
        hi := fa.hi <<< su
        mustZero := (fa.mustZero <<< su) ||| lowMask64 s
        mustOne := fa.mustOne <<< su } := by
  dsimp only
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  have hsm : (UInt64.ofNat s).toNat % 64 = s := by rw [ui64_ofNat_lt64 hs, Nat.mod_eq_of_lt hs]
  have hshl_nat : ∀ x : UInt64, x.toNat ≤ fa.hi.toNat → (x <<< UInt64.ofNat s).toNat = x.toNat * 2 ^ s := by
    intro x hx
    have hlt : x.toNat * 2 ^ s < UInt64.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) hnoovf
    rw [UInt64.toNat_shiftLeft, hsm, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  refine ⟨by rw [hshl_nat fa.lo (Nat.le_trans ha1 ha2), hshl_nat a ha2]; exact Nat.mul_le_mul_right _ ha1,
          by rw [hshl_nat a ha2, hshl_nat fa.hi (Nat.le_refl _)]; exact Nat.mul_le_mul_right _ ha2, ?_, ?_⟩
  · apply ui64_eq_of_testBit; intro i hi
    rw [ui64_testBit_and, ui64_testBit_or, ui64_testBit_shl a hs hi, ui64_testBit_shl fa.mustZero hs hi,
        ui64_testBit_zero]
    by_cases h0 : s = 0
    · subst h0
      have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha3
      rw [ui64_testBit_and, ui64_testBit_zero] at h1
      simp [lowMask64, h1]
    · have hpos : 0 < s := Nat.pos_of_ne_zero h0
      rw [lowMask64_testBit hpos hs]
      by_cases hge : s ≤ i
      · have hnd : decide (i < s) = false := decide_eq_false (by omega)
        have h1 := congrArg (fun x : UInt64 => x.toNat.testBit (i - s)) ha3
        rw [ui64_testBit_and, ui64_testBit_zero] at h1
        simp [hge, hnd, h1]
      · simp [hge]
  · apply ui64_eq_of_testBit; intro i hi
    rw [ui64_testBit_and, ui64_testBit_shl a hs hi, ui64_testBit_shl fa.mustOne hs hi]
    by_cases hge : s ≤ i
    · have h1 := congrArg (fun x : UInt64 => x.toNat.testBit (i - s)) ha4
      rw [ui64_testBit_and] at h1
      simp [hge, h1]
    · simp [hge]

private theorem checkRangeStepsGo_get {cert : IntervalBitmaskCert} {start : Nat} {sts : List RangeProofStep}
    (h : checkRangeStepsGo cert start sts = true) :
    ∀ k (hk : k < sts.length), checkRangeStep cert (start + k) sts[k] = true := by
  induction sts generalizing start with
  | nil => intro k hk; simp at hk
  | cons st rest ih =>
    simp only [checkRangeStepsGo, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have := ih h.2 k' hk'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem checkRangeStep_sound {cert : IntervalBitmaskCert} {env : List UInt64}
    (hwf : checkRangeExprsWf cert.numVars cert.exprs = true)
    (hhyps : rangeHypsHold cert.numVars cert.hyps env)
    {si : Nat} {step : RangeProofStep}
    (hstep : checkRangeStep cert si step = true)
    (hprev : ∀ k (hk : k < cert.steps.length), k < si →
      satisfiesRange (evalRangeExpr cert.exprs env cert.steps[k].exprId) cert.steps[k].fact) :
    satisfiesRange (evalRangeExpr cert.exprs env step.exprId) step.fact := by
  unfold checkRangeStep at hstep
  split at hstep
  · cases hstep
  · rename_i hok
    cases hget : cert.exprs[step.exprId]? with
    | none => simp [hget] at hstep
    | some e =>
      have heval := evalRangeExpr_unfold (env := env) hwf hget
      rw [hget] at hstep
      cases e <;> cases hrule : step.rule <;> rw [hrule] at hstep <;> simp only at hstep
      all_goals try cases hstep
      · -- var / hyp
        rename_i v hIdx
        cases hh : cert.hyps[hIdx]? with
        | none => simp [hh] at hstep
        | some h =>
          simp only [hh, Bool.and_eq_true, decide_eq_true_eq] at hstep
          have hmem : h ∈ cert.hyps := List.mem_of_getElem? hh
          have hsat := (hhyps.2 h hmem).2
          rw [heval]
          dsimp only
          rw [← hstep.1]
          exact satisfiesRange_weaken hsat hstep.2
      · -- var / weaken
        rename_i v prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- const / constVal
        rename_i c
        rw [heval]
        exact satisfiesRange_weaken (satisfiesRange_const c) hstep
      · -- const / weaken
        rename_i c prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- add / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- add / addNoOverflow
        rename_i l r ls rs alignBits
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
              rcases hstep with ⟨⟨⟨⟨⟨⟨hl_id, hr_id⟩, hhi⟩, hlo⟩, hmza⟩, hmzb⟩, himp⟩
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ha := hprev ls hllen hlt.1
              have hb := hprev rs hrlen hlt.2.1
              rw [hpleq, hl_id] at ha
              rw [hpreq, hr_id] at hb
              rw [heval]
              exact satisfiesRange_weaken (satisfiesRange_add ha hb hhi hlo hlt.2.2 hmza hmzb) himp
        · cases hstep
      · -- sub / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- sub / subNoUnderflow
        rename_i l r ls rs
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq] at hstep
              rcases hstep with ⟨⟨hl_id, hr_id, hge⟩, himp⟩
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ha := hprev ls hllen hlt.1
              have hb := hprev rs hrlen hlt.2
              rw [hpleq, hl_id] at ha
              rw [hpreq, hr_id] at hb
              rw [heval]
              exact satisfiesRange_weaken (satisfiesRange_sub ha hb hge) himp
        · cases hstep
      · -- bitAnd / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- bitAnd / bitAndRule
        rename_i l r ls rs
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq] at hstep
              rcases hstep with ⟨⟨hl_id, hr_id⟩, himp⟩
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ha := hprev ls hllen hlt.1
              have hb := hprev rs hrlen hlt.2
              rw [hpleq, hl_id] at ha
              rw [hpreq, hr_id] at hb
              rw [heval]
              exact satisfiesRange_weaken (satisfiesRange_bitand ha hb) himp
        · cases hstep
      · -- bitOr / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- bitOr / bitOrRule
        rename_i l r ls rs
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq] at hstep
              rcases hstep with ⟨⟨hl_id, hr_id⟩, himp⟩
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ha := hprev ls hllen hlt.1
              have hb := hprev rs hrlen hlt.2
              rw [hpleq, hl_id] at ha
              rw [hpreq, hr_id] at hb
              rw [heval]
              exact satisfiesRange_weaken (satisfiesRange_bitor ha hb) himp
        · cases hstep
      · -- bitXor / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- bitXor / bitXorRule
        rename_i l r ls rs
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq] at hstep
              rcases hstep with ⟨⟨hl_id, hr_id⟩, himp⟩
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ha := hprev ls hllen hlt.1
              have hb := hprev rs hrlen hlt.2
              rw [hpleq, hl_id] at ha
              rw [hpreq, hr_id] at hb
              rw [heval]
              exact satisfiesRange_weaken (satisfiesRange_bitxor ha hb) himp
        · cases hstep
      · -- shrConst / weaken
        rename_i a s prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- shrConst / shrConstRule
        rename_i a s aStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpa : cert.steps[aStep]? with
          | none => simp [hpa] at hstep
          | some pa =>
            simp only [hpa, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have halen : aStep < cert.steps.length := list_lt_of_getElem?_some hpa
            have hpaeq : cert.steps[aStep] = pa := list_getElem_of_getElem?_some hpa
            have ha := hprev aStep halen hlt.1
            rw [hpaeq, hstep.1] at ha
            rw [heval]
            exact satisfiesRange_weaken (satisfiesRange_shr ha hlt.2) hstep.2
        · cases hstep
      · -- shlConst / weaken
        rename_i a s prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := hprev prevStep hplen hlt
            rw [hpeq, hstep.1] at hsat
            exact satisfiesRange_weaken hsat hstep.2
        · cases hstep
      · -- shlConst / shlConstRule
        rename_i a s aStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpa : cert.steps[aStep]? with
          | none => simp [hpa] at hstep
          | some pa =>
            simp only [hpa, Bool.and_eq_true, decide_eq_true_eq] at hstep
            rcases hstep with ⟨⟨ha_id, hnoovf⟩, himp⟩
            have halen : aStep < cert.steps.length := list_lt_of_getElem?_some hpa
            have hpaeq : cert.steps[aStep] = pa := list_getElem_of_getElem?_some hpa
            have ha := hprev aStep halen hlt.1
            rw [hpaeq, ha_id] at ha
            rw [heval]
            exact satisfiesRange_weaken (satisfiesRange_shl ha hlt.2 hnoovf) himp
        · cases hstep

/-- Universal soundness of `IntervalBitmask` certificate checking. -/
theorem checkIntervalBitmask_sound (cert : IntervalBitmaskCert)
    (hchk : checkIntervalBitmask cert = true)
    (env : List UInt64) (hhyps : rangeHypsHold cert.numVars cert.hyps env) :
    satisfiesRange (evalRangeExpr cert.exprs env cert.goalExprId) cert.goalFact := by
  unfold checkIntervalBitmask at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, hsteps_ne⟩, _⟩, _⟩, hwf⟩, hsteps⟩, hlast⟩
  have hstep_ok : ∀ k (hk : k < cert.steps.length), checkRangeStep cert k cert.steps[k] = true := by
    intro k hk; simpa using checkRangeStepsGo_get hsteps k hk
  have hall : ∀ n k (hk : k < cert.steps.length), k < n →
      satisfiesRange (evalRangeExpr cert.exprs env cert.steps[k].exprId) cert.steps[k].fact := by
    intro n
    induction n with
    | zero => intro k _ hlt; omega
    | succ m ih =>
      intro k hk hlt
      by_cases hkm : k < m
      · exact ih k hk hkm
      · have hkeq : k = m := by omega
        subst hkeq
        exact checkRangeStep_sound hwf hhyps (hstep_ok k hk) (fun j hj hjk => ih j hj hjk)
  cases hgl : cert.steps.getLast? with
  | none => simp [hgl] at hlast
  | some last =>
    rw [hgl] at hlast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlast
    have hpos : 0 < cert.steps.length := by
      cases hs_eq : cert.steps with
      | nil => exact absurd hs_eq hsteps_ne
      | cons _ _ => simp
    have hlast_idx : cert.steps.length - 1 < cert.steps.length := by omega
    have hlast_eq : cert.steps[cert.steps.length - 1]'hlast_idx = last := by
      have h1 : cert.steps.getLast? = cert.steps[cert.steps.length - 1]? := List.getLast?_eq_getElem?
      rw [hgl, List.getElem?_eq_getElem hlast_idx] at h1
      exact (Option.some.inj h1).symm
    have hsat := hall cert.steps.length (cert.steps.length - 1) hlast_idx (by omega)
    rw [hlast_eq, hlast.1] at hsat
    exact satisfiesRange_weaken hsat hlast.2

-- ============================================================================
-- 2. Theory 2: General Signed / Non-Negative Farkas LIA (`LiaFarkas`)
-- ============================================================================

inductive LiaVarDomain where
  | nonNegU64
  | signedInt
  deriving DecidableEq, Repr

structure LiaConstraint where
  coeffs : List Int
  rhs : Int
  deriving DecidableEq, Repr

structure LiaFarkasCert where
  numVars : Nat
  domain : LiaVarDomain
  hyps : List LiaConstraint
  goal : LiaConstraint
  multipliers : List Int
  scale : Int
  deriving DecidableEq, Repr

def liaDomainOk (domain : LiaVarDomain) (env : List Int) : Prop :=
  match domain with
  | .nonNegU64 => ∀ x, x ∈ env → 0 ≤ x
  | .signedInt => True

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | c :: cs, x :: xs => c * x + dotInt cs xs

def liaConstraintHolds (c : LiaConstraint) (env : List Int) : Prop :=
  dotInt c.coeffs env ≤ c.rhs

def liaSysHolds (numVars : Nat) (hyps : List LiaConstraint) (env : List Int) : Prop :=
  env.length = numVars ∧ ∀ h, h ∈ hyps → liaConstraintHolds h env

def liaColSum (hyps : List LiaConstraint) (mults : List Int) (col : Nat) : Int :=
  match hyps, mults with
  | [], _ => 0
  | _, [] => 0
  | h :: hs, m :: ms => m * h.coeffs.getD col 0 + liaColSum hs ms col

def liaRhsSum (hyps : List LiaConstraint) (mults : List Int) : Int :=
  match hyps, mults with
  | [], _ => 0
  | _, [] => 0
  | h :: hs, m :: ms => m * h.rhs + liaRhsSum hs ms

def checkLiaColsGo (cert : LiaFarkasCert) (col : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let lhs := liaColSum cert.hyps cert.multipliers col
    let rhs := cert.scale * cert.goal.coeffs.getD col 0
    let ok := match cert.domain with
      | .nonNegU64 => decide (rhs ≤ lhs)
      | .signedInt => decide (lhs = rhs)
    ok && checkLiaColsGo cert (col + 1) rem

def checkLiaFarkas (cert : LiaFarkasCert) : Bool :=
  decide (0 < cert.scale) &&
  decide (cert.goal.coeffs.length = cert.numVars) &&
  decide (cert.multipliers.length = cert.hyps.length) &&
  cert.hyps.all (fun h => decide (h.coeffs.length = cert.numVars)) &&
  cert.multipliers.all (fun m => decide (0 ≤ m)) &&
  checkLiaColsGo cert 0 cert.numVars &&
  decide (liaRhsSum cert.hyps cert.multipliers ≤ cert.scale * cert.goal.rhs)

private def liaRowComb (hyps : List LiaConstraint) (mults : List Int) (env : List Int) : Int :=
  match hyps, mults with
  | [], _ => 0
  | _, [] => 0
  | h :: hs, m :: ms => m * dotInt h.coeffs env + liaRowComb hs ms env

private def liaColCombFrom (hyps : List LiaConstraint) (mults : List Int) (col : Nat) : List Int → Int
  | [] => 0
  | x :: xs => liaColSum hyps mults col * x + liaColCombFrom hyps mults (col + 1) xs

private def dotIntFrom (cs : List Int) (col : Nat) : List Int → Int
  | [] => 0
  | x :: xs => cs.getD col 0 * x + dotIntFrom cs (col + 1) xs

private theorem dotInt_eq_dotIntFrom (cs env : List Int) :
    dotInt cs env = dotIntFrom cs 0 env := by
  have aux : ∀ (p s : List Int),
      dotInt s env = dotIntFrom (p ++ s) p.length env := by
    induction env with
    | nil =>
      intro p s; cases s <;> rfl
    | cons x xs ih =>
      intro p s
      cases s with
      | nil =>
        have hnil : ∀ (ys : List Int) (c : Nat), p.length ≤ c → dotIntFrom p c ys = 0 := by
          intro ys
          induction ys with
          | nil => intro c _; rfl
          | cons y ys' ihy =>
            intro c hc
            simp only [dotIntFrom, List.getD, List.getElem?_eq_none hc, Option.getD_none, Int.zero_mul, Int.zero_add]
            exact ihy (c + 1) (by omega)
        simp only [dotInt, dotIntFrom, List.append_nil, List.getD, List.getElem?_eq_none (Nat.le_refl _),
          Option.getD_none, Int.zero_mul, Int.zero_add]
        exact (hnil xs (p.length + 1) (by omega)).symm
      | cons c cs' =>
        simp only [dotInt, dotIntFrom]
        have hget : (p ++ c :: cs').getD p.length 0 = c := by
          simp [List.getD]
        rw [hget]
        have hrec := ih (p ++ [c]) cs'
        simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at hrec
        omega
  simpa using aux [] cs

private theorem liaColCombFrom_nil (col : Nat) (env : List Int) :
    liaColCombFrom [] [] col env = 0 := by
  induction env generalizing col with
  | nil => rfl
  | cons x xs ih =>
    simp only [liaColCombFrom, liaColSum, Int.zero_mul, Int.zero_add]
    exact ih (col + 1)

private theorem liaColCombFrom_cons (h : LiaConstraint) (hs : List LiaConstraint)
    (m : Int) (ms : List Int) (col : Nat) (env : List Int) :
    liaColCombFrom (h :: hs) (m :: ms) col env =
      m * dotIntFrom h.coeffs col env + liaColCombFrom hs ms col env := by
  induction env generalizing col with
  | nil => simp [liaColCombFrom, dotIntFrom]
  | cons x xs ih =>
    simp only [liaColCombFrom, liaColSum, dotIntFrom, ih (col + 1)]
    have h1 : (m * h.coeffs.getD col 0 + liaColSum hs ms col) * x
        = m * (h.coeffs.getD col 0 * x) + liaColSum hs ms col * x := by
      rw [Int.add_mul, Int.mul_assoc]
    have h2 : m * (h.coeffs.getD col 0 * x + dotIntFrom h.coeffs (col + 1) xs)
        = m * (h.coeffs.getD col 0 * x) + m * dotIntFrom h.coeffs (col + 1) xs :=
      Int.mul_add _ _ _
    omega

private theorem liaRowComb_eq_colComb (hyps : List LiaConstraint) (mults : List Int)
    (hlen : mults.length = hyps.length) (env : List Int) :
    liaRowComb hyps mults env = liaColCombFrom hyps mults 0 env := by
  induction hyps generalizing mults with
  | nil =>
    cases mults with
    | nil => exact (liaColCombFrom_nil 0 env).symm
    | cons _ _ => simp at hlen
  | cons h hs ih =>
    cases mults with
    | nil => simp at hlen
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [liaRowComb, liaColCombFrom_cons, ih ms hlen, dotInt_eq_dotIntFrom]

private theorem liaRowComb_le_rhsSum (hyps : List LiaConstraint) (mults : List Int) (env : List Int)
    (hlen : mults.length = hyps.length)
    (hnonneg : ∀ m, m ∈ mults → 0 ≤ m)
    (hhyps : ∀ h, h ∈ hyps → liaConstraintHolds h env) :
    liaRowComb hyps mults env ≤ liaRhsSum hyps mults := by
  induction hyps generalizing mults with
  | nil =>
    cases mults with
    | nil => exact Int.le_refl 0
    | cons _ _ => simp at hlen
  | cons h hs ih =>
    cases mults with
    | nil => simp at hlen
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hm : 0 ≤ m := hnonneg m (by simp)
      have hh : dotInt h.coeffs env ≤ h.rhs := hhyps h (by simp)
      have hmul : m * dotInt h.coeffs env ≤ m * h.rhs := Int.mul_le_mul_of_nonneg_left hh hm
      have hrest := ih ms hlen (fun x hx => hnonneg x (by simp [hx])) (fun x hx => hhyps x (by simp [hx]))
      simp only [liaRowComb, liaRhsSum]
      omega

private theorem checkLiaColsGo_sound {cert : LiaFarkasCert} {start rem : Nat}
    (h : checkLiaColsGo cert start rem = true) :
    ∀ k, k < rem →
      match cert.domain with
      | .nonNegU64 => cert.scale * cert.goal.coeffs.getD (start + k) 0 ≤ liaColSum cert.hyps cert.multipliers (start + k)
      | .signedInt => liaColSum cert.hyps cert.multipliers (start + k) = cert.scale * cert.goal.coeffs.getD (start + k) 0 := by
  induction rem generalizing start with
  | zero => intro k hk; omega
  | succ r ih =>
    simp only [checkLiaColsGo, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero =>
      have h1 := h.1
      cases hd : cert.domain <;> rw [hd] at h1 <;> simp only [decide_eq_true_eq] at h1 <;> simpa using h1
    | succ k' =>
      have := ih h.2 k' (by omega)
      have hidx : start + 1 + k' = start + (k' + 1) := by omega
      rw [hidx] at this
      exact this

private theorem liaColCombFrom_ge_scaled (cert : LiaFarkasCert) (col : Nat) (env : List Int)
    (hdom : liaDomainOk cert.domain env)
    (hcols : ∀ k, k < env.length →
      match cert.domain with
      | .nonNegU64 => cert.scale * cert.goal.coeffs.getD (col + k) 0 ≤ liaColSum cert.hyps cert.multipliers (col + k)
      | .signedInt => liaColSum cert.hyps cert.multipliers (col + k) = cert.scale * cert.goal.coeffs.getD (col + k) 0) :
    cert.scale * dotIntFrom cert.goal.coeffs col env ≤ liaColCombFrom cert.hyps cert.multipliers col env := by
  induction env generalizing col with
  | nil => simp [dotIntFrom, liaColCombFrom]
  | cons x xs ih =>
    simp only [dotIntFrom, liaColCombFrom]
    have h0 := hcols 0 (by simp)
    simp only [Nat.add_zero] at h0
    have hhead : cert.scale * (cert.goal.coeffs.getD col 0 * x) ≤ liaColSum cert.hyps cert.multipliers col * x := by
      cases hd : cert.domain with
      | nonNegU64 =>
        rw [hd] at h0 hdom
        have hx : 0 ≤ x := hdom x (by simp)
        have hmul := Int.mul_le_mul_of_nonneg_right h0 hx
        rw [Int.mul_assoc] at hmul
        exact hmul
      | signedInt =>
        rw [hd] at h0
        rw [h0, Int.mul_assoc]
        exact Int.le_refl _
    have hdom_xs : liaDomainOk cert.domain xs := by
      cases hd : cert.domain with
      | nonNegU64 =>
        rw [hd] at hdom
        intro y hy; exact hdom y (by simp [hy])
      | signedInt => trivial
    have hcols_xs : ∀ k, k < xs.length →
        match cert.domain with
        | .nonNegU64 => cert.scale * cert.goal.coeffs.getD (col + 1 + k) 0 ≤ liaColSum cert.hyps cert.multipliers (col + 1 + k)
        | .signedInt => liaColSum cert.hyps cert.multipliers (col + 1 + k) = cert.scale * cert.goal.coeffs.getD (col + 1 + k) 0 := by
      intro k hk
      have := hcols (k + 1) (by simp; omega)
      have hidx : col + (k + 1) = col + 1 + k := by omega
      rw [hidx] at this
      exact this
    have htail := ih (col + 1) hdom_xs hcols_xs
    have hdist : cert.scale * (cert.goal.coeffs.getD col 0 * x + dotIntFrom cert.goal.coeffs (col + 1) xs)
        = cert.scale * (cert.goal.coeffs.getD col 0 * x) + cert.scale * dotIntFrom cert.goal.coeffs (col + 1) xs :=
      Int.mul_add _ _ _
    omega

/-- Universal soundness of `LiaFarkas` positivity certificates (both `nonNegU64` and `signedInt`). -/
theorem checkLiaFarkas_sound (cert : LiaFarkasCert)
    (hchk : checkLiaFarkas cert = true)
    (env : List Int) (hdom : liaDomainOk cert.domain env)
    (hhyps : liaSysHolds cert.numVars cert.hyps env) :
    liaConstraintHolds cert.goal env := by
  unfold checkLiaFarkas at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hscale, _⟩, hmlen⟩, _⟩, hm_nonneg⟩, hcols⟩, hrhs⟩
  have hcol_all : ∀ k, k < env.length →
      match cert.domain with
      | .nonNegU64 => cert.scale * cert.goal.coeffs.getD (0 + k) 0 ≤ liaColSum cert.hyps cert.multipliers (0 + k)
      | .signedInt => liaColSum cert.hyps cert.multipliers (0 + k) = cert.scale * cert.goal.coeffs.getD (0 + k) 0 := by
    intro k hk
    rw [hhyps.1] at hk
    exact checkLiaColsGo_sound hcols k hk
  have hlow := liaColCombFrom_ge_scaled cert 0 env hdom hcol_all
  have hswap := liaRowComb_eq_colComb cert.hyps cert.multipliers hmlen env
  have hup := liaRowComb_le_rhsSum cert.hyps cert.multipliers env hmlen hm_nonneg hhyps.2
  rw [← dotInt_eq_dotIntFrom] at hlow
  have hscaled : cert.scale * dotInt cert.goal.coeffs env ≤ cert.scale * cert.goal.rhs := by omega
  unfold liaConstraintHolds
  by_cases hle : dotInt cert.goal.coeffs env ≤ cert.goal.rhs
  · exact hle
  · have hlt : cert.goal.rhs < dotInt cert.goal.coeffs env := Int.lt_of_not_ge hle
    have hdiff_pos : 0 < dotInt cert.goal.coeffs env - cert.goal.rhs := by omega
    have hmul_pos : 0 < cert.scale * (dotInt cert.goal.coeffs env - cert.goal.rhs) :=
      Int.mul_pos hscale hdiff_pos
    have hsub : cert.scale * (dotInt cert.goal.coeffs env - cert.goal.rhs)
        = cert.scale * dotInt cert.goal.coeffs env - cert.scale * cert.goal.rhs :=
      Int.mul_sub _ _ _
    omega

-- ============================================================================
-- 3. Theory 3: 64-Bit Bitvector Congruence / Mask-Equivalence (`BvCongruence`)
-- ============================================================================

structure BvMaskFact where
  mask : UInt64
  val : UInt64
  deriving DecidableEq, Repr

inductive BvCongExpr where
  | var (varIdx : Nat)
  | const (value : UInt64)
  | bitNot (arg : Nat)
  | bitAnd (lhs rhs : Nat)
  | bitOr (lhs rhs : Nat)
  | bitXor (lhs rhs : Nat)
  | shlConst (arg shift : Nat)
  | shrConst (arg shift : Nat)
  | addWrap (lhs rhs : Nat)
  deriving DecidableEq, Repr

structure BvCongHyp where
  varIdx : Nat
  fact : BvMaskFact
  deriving DecidableEq, Repr

inductive BvCongRule where
  | hyp (hypIdx : Nat)
  | constVal
  | weaken (prevStep : Nat)
  | bitNotRule (argStep : Nat)
  | bitAndRule (lhsStep rhsStep : Nat)
  | bitOrRule (lhsStep rhsStep : Nat)
  | bitXorRule (lhsStep rhsStep : Nat)
  | shlConstRule (argStep : Nat)
  | shrConstRule (argStep : Nat)
  | addLowBitsRule (lhsStep rhsStep lowBits : Nat)
  deriving DecidableEq, Repr

structure BvCongStep where
  exprId : Nat
  fact : BvMaskFact
  rule : BvCongRule
  deriving DecidableEq, Repr

structure BvCongruenceCert where
  numVars : Nat
  exprs : List BvCongExpr
  hyps : List BvCongHyp
  goalExprId : Nat
  goalFact : BvMaskFact
  steps : List BvCongStep
  deriving DecidableEq, Repr

def bvMaskFactWf (f : BvMaskFact) : Bool :=
  ((f.val &&& ~~~f.mask) == 0)

def bvMaskFactImplies (strong weak : BvMaskFact) : Bool :=
  ((weak.mask &&& strong.mask) == weak.mask) && ((strong.val &&& weak.mask) == weak.val)

def satisfiesBvMask (v : UInt64) (f : BvMaskFact) : Prop :=
  (v &&& f.mask) = f.val

def evalBvExprAux : List BvCongExpr → List UInt64 → Nat → Nat → UInt64
  | _, _, 0, _ => 0
  | exprs, env, fuel + 1, eid =>
    match exprs[eid]? with
    | none => 0
    | some (.var idx) => env.getD idx 0
    | some (.const c) => c
    | some (.bitNot a) => ~~~(evalBvExprAux exprs env fuel a)
    | some (.bitAnd l r) => evalBvExprAux exprs env fuel l &&& evalBvExprAux exprs env fuel r
    | some (.bitOr l r) => evalBvExprAux exprs env fuel l ||| evalBvExprAux exprs env fuel r
    | some (.bitXor l r) => evalBvExprAux exprs env fuel l ^^^ evalBvExprAux exprs env fuel r
    | some (.shlConst a s) => evalBvExprAux exprs env fuel a <<< UInt64.ofNat s
    | some (.shrConst a s) => evalBvExprAux exprs env fuel a >>> UInt64.ofNat s
    | some (.addWrap l r) => evalBvExprAux exprs env fuel l + evalBvExprAux exprs env fuel r

def evalBvExpr (exprs : List BvCongExpr) (env : List UInt64) (eid : Nat) : UInt64 :=
  evalBvExprAux exprs env (eid + 1) eid

def bvExprWfAt (numVars : Nat) (i : Nat) : BvCongExpr → Bool
  | .var v => decide (v < numVars)
  | .const _ => true
  | .bitNot a => decide (a < i)
  | .bitAnd l r | .bitOr l r | .bitXor l r | .addWrap l r => decide (l < i ∧ r < i)
  | .shlConst a s | .shrConst a s => decide (a < i ∧ s < 64)

def checkBvExprsWfGo (numVars : Nat) (idx : Nat) : List BvCongExpr → Bool
  | [] => true
  | e :: rest => bvExprWfAt numVars idx e && checkBvExprsWfGo numVars (idx + 1) rest

def checkBvExprsWf (numVars : Nat) (exprs : List BvCongExpr) : Bool :=
  checkBvExprsWfGo numVars 0 exprs

def bvHypsHold (numVars : Nat) (hyps : List BvCongHyp) (env : List UInt64) : Prop :=
  env.length = numVars ∧
  ∀ h, h ∈ hyps → h.varIdx < env.length ∧ satisfiesBvMask (env.getD h.varIdx 0) h.fact

def checkBvStep (cert : BvCongruenceCert) (si : Nat) (step : BvCongStep) : Bool :=
  if !(decide (step.exprId < cert.exprs.length) && bvMaskFactWf step.fact) then
    false
  else
    match cert.exprs[step.exprId]?, step.rule with
    | some (.var v), .hyp hIdx =>
      match cert.hyps[hIdx]? with
      | some h => decide (h.varIdx = v) && bvMaskFactWf h.fact && bvMaskFactImplies h.fact step.fact
      | none => false
    | some (.const c), .constVal =>
      bvMaskFactImplies { mask := 0xffffffffffffffff, val := c } step.fact
    | some _, .weaken prevStep =>
      if decide (prevStep < si) then
        match cert.steps[prevStep]? with
        | some prev => decide (prev.exprId = step.exprId) && bvMaskFactImplies prev.fact step.fact
        | none => false
      else false
    | some (.bitNot a), .bitNotRule aStep =>
      if decide (aStep < si) then
        match cert.steps[aStep]? with
        | some pa =>
          decide (pa.exprId = a) &&
          bvMaskFactImplies { mask := pa.fact.mask, val := (~~~pa.fact.val) &&& pa.fact.mask } step.fact
        | none => false
      else false
    | some (.bitAnd l r), .bitAndRule ls rs =>
      if decide (ls < si ∧ rs < si) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          let dm := ((pl.fact.mask &&& ~~~pl.fact.val) ||| (pr.fact.mask &&& ~~~pr.fact.val)) ||| (pl.fact.val &&& pr.fact.val)
          let dv := pl.fact.val &&& pr.fact.val
          decide (pl.exprId = l ∧ pr.exprId = r) && bvMaskFactImplies { mask := dm, val := dv } step.fact
        | _, _ => false
      else false
    | some (.bitOr l r), .bitOrRule ls rs =>
      if decide (ls < si ∧ rs < si) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          let dm := ((pl.fact.mask &&& ~~~pl.fact.val) &&& (pr.fact.mask &&& ~~~pr.fact.val)) ||| (pl.fact.val ||| pr.fact.val)
          let dv := pl.fact.val ||| pr.fact.val
          decide (pl.exprId = l ∧ pr.exprId = r) && bvMaskFactImplies { mask := dm, val := dv } step.fact
        | _, _ => false
      else false
    | some (.bitXor l r), .bitXorRule ls rs =>
      if decide (ls < si ∧ rs < si) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          let dm := pl.fact.mask &&& pr.fact.mask
          let dv := (pl.fact.val ^^^ pr.fact.val) &&& dm
          decide (pl.exprId = l ∧ pr.exprId = r) && bvMaskFactImplies { mask := dm, val := dv } step.fact
        | _, _ => false
      else false
    | some (.shlConst a s), .shlConstRule aStep =>
      if decide (aStep < si ∧ s < 64) then
        match cert.steps[aStep]? with
        | some pa =>
          let su := UInt64.ofNat s
          let dm := (pa.fact.mask <<< su) ||| lowMask64 s
          let dv := pa.fact.val <<< su
          decide (pa.exprId = a) && bvMaskFactImplies { mask := dm, val := dv } step.fact
        | none => false
      else false
    | some (.shrConst a s), .shrConstRule aStep =>
      if decide (aStep < si ∧ s < 64) then
        match cert.steps[aStep]? with
        | some pa =>
          let su := UInt64.ofNat s
          let dm := (pa.fact.mask >>> su) ||| shrUpperZeroMask64 s
          let dv := pa.fact.val >>> su
          decide (pa.exprId = a) && bvMaskFactImplies { mask := dm, val := dv } step.fact
        | none => false
      else false
    | some (.addWrap l r), .addLowBitsRule ls rs lowBits =>
      if decide (ls < si ∧ rs < si ∧ lowBits ≤ 64) then
        match cert.steps[ls]?, cert.steps[rs]? with
        | some pl, some pr =>
          let lm := lowMask64 lowBits
          decide (pl.exprId = l ∧ pr.exprId = r) &&
          ((pl.fact.mask &&& lm) == lm) &&
          ((pr.fact.mask &&& lm) == lm) &&
          bvMaskFactImplies { mask := lm, val := (pl.fact.val + pr.fact.val) &&& lm } step.fact
        | _, _ => false
      else false
    | _, _ => false

def checkBvStepsGo (cert : BvCongruenceCert) (si : Nat) : List BvCongStep → Bool
  | [] => true
  | st :: rest => checkBvStep cert si st && checkBvStepsGo cert (si + 1) rest

def checkBvCongruence (cert : BvCongruenceCert) : Bool :=
  !cert.exprs.isEmpty &&
  !cert.steps.isEmpty &&
  decide (cert.goalExprId < cert.exprs.length) &&
  bvMaskFactWf cert.goalFact &&
  checkBvExprsWf cert.numVars cert.exprs &&
  checkBvStepsGo cert 0 cert.steps &&
  match cert.steps.getLast? with
  | some last => decide (last.exprId = cert.goalExprId) && bvMaskFactImplies last.fact cert.goalFact
  | none => false

private theorem checkBvExprsWf_sound {numVars start : Nat} {es : List BvCongExpr}
    (h : checkBvExprsWfGo numVars start es = true) :
    ∀ k (hk : k < es.length), bvExprWfAt numVars (start + k) es[k] = true := by
  induction es generalizing start with
  | nil => intro k hk; simp at hk
  | cons e rest ih =>
    simp only [checkBvExprsWfGo, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have := ih h.2 k' hk'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem evalBvExprAux_fuel_eq {numVars : Nat} {exprs : List BvCongExpr} {env : List UInt64}
    (hwf : checkBvExprsWf numVars exprs = true) :
    ∀ n eid, eid < n → ∀ f1 f2, eid < f1 → eid < f2 →
      evalBvExprAux exprs env f1 eid = evalBvExprAux exprs env f2 eid := by
  have hall : ∀ k (hk : k < exprs.length), bvExprWfAt numVars k exprs[k] = true := by
    intro k hk; simpa using checkBvExprsWf_sound hwf k hk
  intro n
  induction n with
  | zero => intro eid h; omega
  | succ k ih =>
    intro eid heid f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        cases hget : exprs[eid]? with
        | none => simp [evalBvExprAux, hget]
        | some e =>
          have hlen : eid < exprs.length := list_lt_of_getElem?_some hget
          have heq : exprs[eid] = e := list_getElem_of_getElem?_some hget
          have hwe : bvExprWfAt numVars eid e = true := by rw [← heq]; exact hall eid hlen
          cases e with
          | var v => simp [evalBvExprAux, hget]
          | const c => simp [evalBvExprAux, hget]
          | bitNot a =>
            simp only [bvExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalBvExprAux, hget]
            rw [ih a (by omega) f1' f2' (by omega) (by omega)]
          | bitAnd l r =>
            simp only [bvExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalBvExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega), ih r (by omega) f1' f2' (by omega) (by omega)]
          | bitOr l r =>
            simp only [bvExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalBvExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega), ih r (by omega) f1' f2' (by omega) (by omega)]
          | bitXor l r =>
            simp only [bvExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalBvExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega), ih r (by omega) f1' f2' (by omega) (by omega)]
          | shlConst a s =>
            simp only [bvExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalBvExprAux, hget]
            rw [ih a (by omega) f1' f2' (by omega) (by omega)]
          | shrConst a s =>
            simp only [bvExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalBvExprAux, hget]
            rw [ih a (by omega) f1' f2' (by omega) (by omega)]
          | addWrap l r =>
            simp only [bvExprWfAt, decide_eq_true_eq] at hwe
            simp only [evalBvExprAux, hget]
            rw [ih l (by omega) f1' f2' (by omega) (by omega), ih r (by omega) f1' f2' (by omega) (by omega)]

private theorem evalBvExpr_unfold {numVars : Nat} {exprs : List BvCongExpr} {env : List UInt64}
    (hwf : checkBvExprsWf numVars exprs = true) {eid : Nat} {e : BvCongExpr}
    (hget : exprs[eid]? = some e) :
    evalBvExpr exprs env eid =
      match e with
      | .var idx => env.getD idx 0
      | .const c => c
      | .bitNot a => ~~~(evalBvExpr exprs env a)
      | .bitAnd l r => evalBvExpr exprs env l &&& evalBvExpr exprs env r
      | .bitOr l r => evalBvExpr exprs env l ||| evalBvExpr exprs env r
      | .bitXor l r => evalBvExpr exprs env l ^^^ evalBvExpr exprs env r
      | .shlConst a s => evalBvExpr exprs env a <<< UInt64.ofNat s
      | .shrConst a s => evalBvExpr exprs env a >>> UInt64.ofNat s
      | .addWrap l r => evalBvExpr exprs env l + evalBvExpr exprs env r := by
  have hlen : eid < exprs.length := list_lt_of_getElem?_some hget
  have heq : exprs[eid] = e := list_getElem_of_getElem?_some hget
  have hwe : bvExprWfAt numVars eid e = true := by
    rw [← heq]; simpa using checkBvExprsWf_sound hwf eid hlen
  conv => lhs; unfold evalBvExpr
  cases e with
  | var idx => simp [evalBvExprAux, hget]
  | const c => simp [evalBvExprAux, hget]
  | bitNot a =>
    simp only [bvExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalBvExprAux, hget]
    rw [evalBvExprAux_fuel_eq hwf (a + 1) a (by omega) eid (a + 1) hwe (by omega)]
    rfl
  | bitAnd l r =>
    simp only [bvExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalBvExprAux, hget]
    rw [evalBvExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalBvExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl
  | bitOr l r =>
    simp only [bvExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalBvExprAux, hget]
    rw [evalBvExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalBvExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl
  | bitXor l r =>
    simp only [bvExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalBvExprAux, hget]
    rw [evalBvExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalBvExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl
  | shlConst a s =>
    simp only [bvExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalBvExprAux, hget]
    rw [evalBvExprAux_fuel_eq hwf (a + 1) a (by omega) eid (a + 1) hwe.1 (by omega)]
    rfl
  | shrConst a s =>
    simp only [bvExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalBvExprAux, hget]
    rw [evalBvExprAux_fuel_eq hwf (a + 1) a (by omega) eid (a + 1) hwe.1 (by omega)]
    rfl
  | addWrap l r =>
    simp only [bvExprWfAt, decide_eq_true_eq] at hwe
    simp only [evalBvExprAux, hget]
    rw [evalBvExprAux_fuel_eq hwf (l + 1) l (by omega) eid (l + 1) hwe.1 (by omega),
        evalBvExprAux_fuel_eq hwf (r + 1) r (by omega) eid (r + 1) hwe.2 (by omega)]
    rfl

private theorem satisfiesBvMask_weaken {v : UInt64} {strong weak : BvMaskFact}
    (hs : satisfiesBvMask v strong) (himp : bvMaskFactImplies strong weak = true) :
    satisfiesBvMask v weak := by
  simp only [bvMaskFactImplies, Bool.and_eq_true, beq_iff_eq] at himp
  unfold satisfiesBvMask at hs ⊢
  apply ui64_eq_of_testBit; intro i _
  have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) hs
  have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) himp.1
  have h3 := congrArg (fun x : UInt64 => x.toNat.testBit i) himp.2
  simp only [ui64_testBit_and] at h1 h2 h3 ⊢
  cases hv' : v.toNat.testBit i <;> cases hsm' : strong.mask.toNat.testBit i <;>
    cases hsv' : strong.val.toNat.testBit i <;> cases hwm' : weak.mask.toNat.testBit i <;>
    cases hwv' : weak.val.toNat.testBit i <;> simp_all

private theorem satisfiesBvMask_const (c : UInt64) :
    satisfiesBvMask c { mask := 0xffffffffffffffff, val := c } := by
  unfold satisfiesBvMask
  apply ui64_eq_of_testBit; intro i hi
  rw [ui64_testBit_and, ui64_testBit_max hi, Bool.and_true]

private theorem satisfiesBvMask_not {a : UInt64} {fa : BvMaskFact}
    (hwf : bvMaskFactWf fa = true) (ha : satisfiesBvMask a fa) :
    satisfiesBvMask (~~~a) { mask := fa.mask, val := (~~~fa.val) &&& fa.mask } := by
  simp only [bvMaskFactWf, beq_iff_eq] at hwf
  unfold satisfiesBvMask at ha ⊢
  apply ui64_eq_of_testBit; intro i hi
  have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha
  have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hwf
  rw [ui64_testBit_and, ui64_testBit_not fa.mask hi, ui64_testBit_zero] at h2
  rw [ui64_testBit_and] at h1
  rw [ui64_testBit_and, ui64_testBit_not a hi, ui64_testBit_and, ui64_testBit_not fa.val hi]
  cases ha' : a.toNat.testBit i <;> cases hm' : fa.mask.toNat.testBit i <;> cases hv' : fa.val.toNat.testBit i <;> simp_all

private theorem satisfiesBvMask_and {a b : UInt64} {fa fb : BvMaskFact}
    (hwfa : bvMaskFactWf fa = true) (hwfb : bvMaskFactWf fb = true)
    (ha : satisfiesBvMask a fa) (hb : satisfiesBvMask b fb) :
    satisfiesBvMask (a &&& b)
      { mask := ((fa.mask &&& ~~~fa.val) ||| (fb.mask &&& ~~~fb.val)) ||| (fa.val &&& fb.val)
        val := fa.val &&& fb.val } := by
  simp only [bvMaskFactWf, beq_iff_eq] at hwfa hwfb
  unfold satisfiesBvMask at ha hb ⊢
  apply ui64_eq_of_testBit; intro i hi
  have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha
  have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb
  have h3 := congrArg (fun x : UInt64 => x.toNat.testBit i) hwfa
  have h4 := congrArg (fun x : UInt64 => x.toNat.testBit i) hwfb
  simp only [ui64_testBit_and, ui64_testBit_or, ui64_testBit_not _ hi, ui64_testBit_zero] at h1 h2 h3 h4 ⊢
  cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
    cases hma' : fa.mask.toNat.testBit i <;> cases hva' : fa.val.toNat.testBit i <;>
    cases hmb' : fb.mask.toNat.testBit i <;> cases hvb' : fb.val.toNat.testBit i <;> simp_all

private theorem satisfiesBvMask_or {a b : UInt64} {fa fb : BvMaskFact}
    (hwfa : bvMaskFactWf fa = true) (hwfb : bvMaskFactWf fb = true)
    (ha : satisfiesBvMask a fa) (hb : satisfiesBvMask b fb) :
    satisfiesBvMask (a ||| b)
      { mask := ((fa.mask &&& ~~~fa.val) &&& (fb.mask &&& ~~~fb.val)) ||| (fa.val ||| fb.val)
        val := fa.val ||| fb.val } := by
  simp only [bvMaskFactWf, beq_iff_eq] at hwfa hwfb
  unfold satisfiesBvMask at ha hb ⊢
  apply ui64_eq_of_testBit; intro i hi
  have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha
  have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb
  have h3 := congrArg (fun x : UInt64 => x.toNat.testBit i) hwfa
  have h4 := congrArg (fun x : UInt64 => x.toNat.testBit i) hwfb
  simp only [ui64_testBit_and, ui64_testBit_or, ui64_testBit_not _ hi, ui64_testBit_zero] at h1 h2 h3 h4 ⊢
  cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
    cases hma' : fa.mask.toNat.testBit i <;> cases hva' : fa.val.toNat.testBit i <;>
    cases hmb' : fb.mask.toNat.testBit i <;> cases hvb' : fb.val.toNat.testBit i <;> simp_all

private theorem satisfiesBvMask_xor {a b : UInt64} {fa fb : BvMaskFact}
    (ha : satisfiesBvMask a fa) (hb : satisfiesBvMask b fb) :
    let dm := fa.mask &&& fb.mask
    satisfiesBvMask (a ^^^ b) { mask := dm, val := (fa.val ^^^ fb.val) &&& dm } := by
  dsimp only
  unfold satisfiesBvMask at ha hb ⊢
  apply ui64_eq_of_testBit; intro i _
  have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha
  have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb
  simp only [ui64_testBit_and, ui64_testBit_xor] at h1 h2 ⊢
  cases ha' : a.toNat.testBit i <;> cases hb' : b.toNat.testBit i <;>
    cases hma' : fa.mask.toNat.testBit i <;> cases hva' : fa.val.toNat.testBit i <;>
    cases hmb' : fb.mask.toNat.testBit i <;> cases hvb' : fb.val.toNat.testBit i <;> simp_all

private theorem satisfiesBvMask_shl {a : UInt64} {fa : BvMaskFact} {s : Nat}
    (ha : satisfiesBvMask a fa) (hs : s < 64) :
    let su := UInt64.ofNat s
    satisfiesBvMask (a <<< su) { mask := (fa.mask <<< su) ||| lowMask64 s, val := fa.val <<< su } := by
  dsimp only
  unfold satisfiesBvMask at ha ⊢
  apply ui64_eq_of_testBit; intro i hi
  rw [ui64_testBit_and, ui64_testBit_or, ui64_testBit_shl a hs hi, ui64_testBit_shl fa.mask hs hi,
      ui64_testBit_shl fa.val hs hi]
  by_cases h0 : s = 0
  · subst h0
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha
    rw [ui64_testBit_and] at h1
    simp [lowMask64, h1]
  · have hpos : 0 < s := Nat.pos_of_ne_zero h0
    rw [lowMask64_testBit hpos hs]
    by_cases hge : s ≤ i
    · have hnd : decide (i < s) = false := decide_eq_false (by omega)
      have h1 := congrArg (fun x : UInt64 => x.toNat.testBit (i - s)) ha
      rw [ui64_testBit_and] at h1
      simp [hge, hnd, h1]
    · simp [hge]

private theorem satisfiesBvMask_shr {a : UInt64} {fa : BvMaskFact} {s : Nat}
    (_hwf : bvMaskFactWf fa = true) (ha : satisfiesBvMask a fa) (hs : s < 64) :
    let su := UInt64.ofNat s
    satisfiesBvMask (a >>> su) { mask := (fa.mask >>> su) ||| shrUpperZeroMask64 s, val := fa.val >>> su } := by
  dsimp only
  unfold satisfiesBvMask at ha ⊢
  apply ui64_eq_of_testBit; intro i hi
  rw [ui64_testBit_and, ui64_testBit_or, ui64_testBit_shr a hs i, ui64_testBit_shr fa.mask hs i,
      ui64_testBit_shr fa.val hs i]
  by_cases h0 : s = 0
  · subst h0
    have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha
    rw [ui64_testBit_and] at h1
    simp [shrUpperZeroMask64, h1]
  · have hpos : 0 < s := Nat.pos_of_ne_zero h0
    rw [shrUpperZeroMask64_testBit hpos hs hi]
    by_cases hlt : s + i < 64
    · have hnd : decide (64 ≤ s + i) = false := decide_eq_false (by omega)
      have h1 := congrArg (fun x : UInt64 => x.toNat.testBit (s + i)) ha
      rw [ui64_testBit_and] at h1
      simp [hnd, h1]
    · have hge : 64 ≤ s + i := by omega
      have ha_f : a.toNat.testBit (s + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt_size
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      have hv_f : fa.val.toNat.testBit (s + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fa.val.toNat_lt_size
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      simp [ha_f, hv_f]

private theorem satisfiesBvMask_addLowBits {a b : UInt64} {fa fb : BvMaskFact} {lowBits : Nat}
    (ha : satisfiesBvMask a fa) (hb : satisfiesBvMask b fb)
    (hlb : lowBits ≤ 64)
    (hma : (fa.mask &&& lowMask64 lowBits) = lowMask64 lowBits)
    (hmb : (fb.mask &&& lowMask64 lowBits) = lowMask64 lowBits) :
    let lm := lowMask64 lowBits
    satisfiesBvMask (a + b) { mask := lm, val := (fa.val + fb.val) &&& lm } := by
  dsimp only
  unfold satisfiesBvMask at ha hb ⊢
  by_cases h0 : lowBits = 0
  · subst h0; apply ui64_eq_of_toNat; simp [lowMask64]
  · by_cases h64 : lowBits = 64
    · subst h64
      have hlm : lowMask64 64 = 0xffffffffffffffff := by decide
      rw [hlm] at hma hmb ⊢
      have ha_eq : a = fa.val := by
        apply ui64_eq_of_testBit; intro i hi
        have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha
        have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hma
        rw [ui64_testBit_and, ui64_testBit_max hi, Bool.and_true] at h2
        rw [ui64_testBit_and, h2, Bool.and_true] at h1
        exact h1
      have hb_eq : b = fb.val := by
        apply ui64_eq_of_testBit; intro i hi
        have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb
        have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hmb
        rw [ui64_testBit_and, ui64_testBit_max hi, Bool.and_true] at h2
        rw [ui64_testBit_and, h2, Bool.and_true] at h1
        exact h1
      rw [ha_eq, hb_eq]
    · have hpos : 0 < lowBits := Nat.pos_of_ne_zero h0
      have hlt : lowBits < 64 := by omega
      have hmask_nat : (lowMask64 lowBits).toNat = 2 ^ lowBits - 1 := lowMask64_toNat_lt64 hpos hlt
      have ha_lm : a &&& lowMask64 lowBits = fa.val &&& lowMask64 lowBits := by
        apply ui64_eq_of_testBit; intro i _
        have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) ha
        have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hma
        simp only [ui64_testBit_and] at h1 h2 ⊢
        cases ha' : a.toNat.testBit i <;> cases hma' : fa.mask.toNat.testBit i <;>
          cases hva' : fa.val.toNat.testBit i <;> cases hl' : (lowMask64 lowBits).toNat.testBit i <;>
          (try simp_all) <;> omega
      have hb_lm : b &&& lowMask64 lowBits = fb.val &&& lowMask64 lowBits := by
        apply ui64_eq_of_testBit; intro i _
        have h1 := congrArg (fun x : UInt64 => x.toNat.testBit i) hb
        have h2 := congrArg (fun x : UInt64 => x.toNat.testBit i) hmb
        simp only [ui64_testBit_and] at h1 h2 ⊢
        cases hb' : b.toNat.testBit i <;> cases hmb' : fb.mask.toNat.testBit i <;>
          cases hvb' : fb.val.toNat.testBit i <;> cases hl' : (lowMask64 lowBits).toNat.testBit i <;>
          (try simp_all) <;> omega
      have ha_mod : a.toNat % 2 ^ lowBits = fa.val.toNat % 2 ^ lowBits := by
        have h := congrArg UInt64.toNat ha_lm
        rwa [UInt64.toNat_and, UInt64.toNat_and, hmask_nat,
             Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h
      have hb_mod : b.toNat % 2 ^ lowBits = fb.val.toNat % 2 ^ lowBits := by
        have h := congrArg UInt64.toNat hb_lm
        rwa [UInt64.toNat_and, UInt64.toNat_and, hmask_nat,
             Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h
      have hdvd : 2 ^ lowBits ∣ UInt64.size := by
        have hsize : UInt64.size = 2 ^ 64 := by decide
        rw [hsize]
        exact Nat.pow_dvd_pow 2 (by omega)
      apply ui64_eq_of_toNat
      rw [UInt64.toNat_and, UInt64.toNat_and, hmask_nat,
          Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
          UInt64.toNat_add, UInt64.toNat_add,
          Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
          Nat.add_mod, ha_mod, hb_mod, ← Nat.add_mod]

private theorem checkBvStepsGo_get {cert : BvCongruenceCert} {start : Nat} {sts : List BvCongStep}
    (h : checkBvStepsGo cert start sts = true) :
    ∀ k (hk : k < sts.length), checkBvStep cert (start + k) sts[k] = true := by
  induction sts generalizing start with
  | nil => intro k hk; simp at hk
  | cons st rest ih =>
    simp only [checkBvStepsGo, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have := ih h.2 k' hk'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem checkBvStep_wf {cert : BvCongruenceCert} {si : Nat} {step : BvCongStep}
    (hstep : checkBvStep cert si step = true) : bvMaskFactWf step.fact = true := by
  unfold checkBvStep at hstep
  split at hstep
  · cases hstep
  · rename_i hok
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hok
    cases hwf : bvMaskFactWf step.fact with
    | true => rfl
    | false => exact absurd hwf hok.2

private theorem checkBvStep_sound {cert : BvCongruenceCert} {env : List UInt64}
    (hwf : checkBvExprsWf cert.numVars cert.exprs = true)
    (hhyps : bvHypsHold cert.numVars cert.hyps env)
    {si : Nat} {step : BvCongStep}
    (hstep : checkBvStep cert si step = true)
    (hprev : ∀ k (hk : k < cert.steps.length), k < si →
      bvMaskFactWf cert.steps[k].fact = true ∧
      satisfiesBvMask (evalBvExpr cert.exprs env cert.steps[k].exprId) cert.steps[k].fact) :
    satisfiesBvMask (evalBvExpr cert.exprs env step.exprId) step.fact := by
  unfold checkBvStep at hstep
  split at hstep
  · cases hstep
  · cases hget : cert.exprs[step.exprId]? with
    | none => simp [hget] at hstep
    | some e =>
      have heval := evalBvExpr_unfold (env := env) hwf hget
      rw [hget] at hstep
      cases e <;> cases hrule : step.rule <;> rw [hrule] at hstep <;> simp only at hstep
      all_goals try cases hstep
      · -- var / hyp
        rename_i v hIdx
        cases hh : cert.hyps[hIdx]? with
        | none => simp [hh] at hstep
        | some h =>
          simp only [hh, Bool.and_eq_true, decide_eq_true_eq] at hstep
          have hmem : h ∈ cert.hyps := List.mem_of_getElem? hh
          have hsat := (hhyps.2 h hmem).2
          rw [heval]
          dsimp only
          rw [← hstep.1.1]
          exact satisfiesBvMask_weaken hsat hstep.2
      · -- var / weaken
        rename_i v prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- const / constVal
        rename_i c
        rw [heval]; exact satisfiesBvMask_weaken (satisfiesBvMask_const c) hstep
      · -- const / weaken
        rename_i c prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- bitNot / weaken
        rename_i a prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- bitNot / bitNotRule
        rename_i a aStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpa : cert.steps[aStep]? with
          | none => simp [hpa] at hstep
          | some pa =>
            simp only [hpa, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have halen : aStep < cert.steps.length := list_lt_of_getElem?_some hpa
            have hpaeq : cert.steps[aStep] = pa := list_getElem_of_getElem?_some hpa
            have ⟨hwfa, ha⟩ := hprev aStep halen hlt
            rw [hpaeq] at hwfa ha; rw [hstep.1] at ha
            rw [heval]; exact satisfiesBvMask_weaken (satisfiesBvMask_not hwfa ha) hstep.2
        · cases hstep
      · -- bitAnd / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- bitAnd / bitAndRule
        rename_i l r ls rs
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq] at hstep
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ⟨hwfa, ha⟩ := hprev ls hllen hlt.1
              have ⟨hwfb, hb⟩ := hprev rs hrlen hlt.2
              rw [hpleq] at hwfa ha; rw [hstep.1.1] at ha
              rw [hpreq] at hwfb hb; rw [hstep.1.2] at hb
              rw [heval]; exact satisfiesBvMask_weaken (satisfiesBvMask_and hwfa hwfb ha hb) hstep.2
        · cases hstep
      · -- bitOr / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- bitOr / bitOrRule
        rename_i l r ls rs
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq] at hstep
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ⟨hwfa, ha⟩ := hprev ls hllen hlt.1
              have ⟨hwfb, hb⟩ := hprev rs hrlen hlt.2
              rw [hpleq] at hwfa ha; rw [hstep.1.1] at ha
              rw [hpreq] at hwfb hb; rw [hstep.1.2] at hb
              rw [heval]; exact satisfiesBvMask_weaken (satisfiesBvMask_or hwfa hwfb ha hb) hstep.2
        · cases hstep
      · -- bitXor / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- bitXor / bitXorRule
        rename_i l r ls rs
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq] at hstep
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ha := (hprev ls hllen hlt.1).2
              have hb := (hprev rs hrlen hlt.2).2
              rw [hpleq, hstep.1.1] at ha
              rw [hpreq, hstep.1.2] at hb
              rw [heval]; exact satisfiesBvMask_weaken (satisfiesBvMask_xor ha hb) hstep.2
        · cases hstep
      · -- shlConst / weaken
        rename_i a s prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- shlConst / shlConstRule
        rename_i a s aStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpa : cert.steps[aStep]? with
          | none => simp [hpa] at hstep
          | some pa =>
            simp only [hpa, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have halen : aStep < cert.steps.length := list_lt_of_getElem?_some hpa
            have hpaeq : cert.steps[aStep] = pa := list_getElem_of_getElem?_some hpa
            have ha := (hprev aStep halen hlt.1).2
            rw [hpaeq, hstep.1] at ha
            rw [heval]; exact satisfiesBvMask_weaken (satisfiesBvMask_shl ha hlt.2) hstep.2
        · cases hstep
      · -- shrConst / weaken
        rename_i a s prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- shrConst / shrConstRule
        rename_i a s aStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpa : cert.steps[aStep]? with
          | none => simp [hpa] at hstep
          | some pa =>
            simp only [hpa, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have halen : aStep < cert.steps.length := list_lt_of_getElem?_some hpa
            have hpaeq : cert.steps[aStep] = pa := list_getElem_of_getElem?_some hpa
            have ⟨hwfa, ha⟩ := hprev aStep halen hlt.1
            rw [hpaeq] at hwfa ha; rw [hstep.1] at ha
            rw [heval]; exact satisfiesBvMask_weaken (satisfiesBvMask_shr hwfa ha hlt.2) hstep.2
        · cases hstep
      · -- addWrap / weaken
        rename_i l r prevStep
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hp : cert.steps[prevStep]? with
          | none => simp [hp] at hstep
          | some prev =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hplen : prevStep < cert.steps.length := list_lt_of_getElem?_some hp
            have hpeq : cert.steps[prevStep] = prev := list_getElem_of_getElem?_some hp
            have hsat := (hprev prevStep hplen hlt).2
            rw [hpeq, hstep.1] at hsat
            exact satisfiesBvMask_weaken hsat hstep.2
        · cases hstep
      · -- addWrap / addLowBitsRule
        rename_i l r ls rs lowBits
        split at hstep
        · rename_i hlt; simp only [decide_eq_true_eq] at hlt
          cases hpl : cert.steps[ls]? with
          | none => simp [hpl] at hstep
          | some pl =>
            cases hpr : cert.steps[rs]? with
            | none => simp [hpl, hpr] at hstep
            | some pr =>
              simp only [hpl, hpr, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
              rcases hstep with ⟨⟨⟨⟨hl_id, hr_id⟩, hma⟩, hmb⟩, himp⟩
              have hllen : ls < cert.steps.length := list_lt_of_getElem?_some hpl
              have hrlen : rs < cert.steps.length := list_lt_of_getElem?_some hpr
              have hpleq : cert.steps[ls] = pl := list_getElem_of_getElem?_some hpl
              have hpreq : cert.steps[rs] = pr := list_getElem_of_getElem?_some hpr
              have ha := (hprev ls hllen hlt.1).2
              have hb := (hprev rs hrlen hlt.2.1).2
              rw [hpleq, hl_id] at ha
              rw [hpreq, hr_id] at hb
              rw [heval]
              exact satisfiesBvMask_weaken (satisfiesBvMask_addLowBits ha hb hlt.2.2 hma hmb) himp
        · cases hstep

/-- Universal soundness of `BvCongruence` 64-bit bitvector mask-equivalence certificates. -/
theorem checkBvCongruence_sound (cert : BvCongruenceCert)
    (hchk : checkBvCongruence cert = true)
    (env : List UInt64) (hhyps : bvHypsHold cert.numVars cert.hyps env) :
    satisfiesBvMask (evalBvExpr cert.exprs env cert.goalExprId) cert.goalFact := by
  unfold checkBvCongruence at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, hsteps_ne⟩, _⟩, _⟩, hwf⟩, hsteps⟩, hlast⟩
  have hstep_ok : ∀ k (hk : k < cert.steps.length), checkBvStep cert k cert.steps[k] = true := by
    intro k hk; simpa using checkBvStepsGo_get hsteps k hk
  have hall : ∀ n k (hk : k < cert.steps.length), k < n →
      bvMaskFactWf cert.steps[k].fact = true ∧
      satisfiesBvMask (evalBvExpr cert.exprs env cert.steps[k].exprId) cert.steps[k].fact := by
    intro n
    induction n with
    | zero => intro k _ hlt; omega
    | succ m ih =>
      intro k hk hlt
      by_cases hkm : k < m
      · exact ih k hk hkm
      · have hkeq : k = m := by omega
        subst hkeq
        exact ⟨checkBvStep_wf (hstep_ok k hk),
               checkBvStep_sound hwf hhyps (hstep_ok k hk) (fun j hj hjk => ih j hj hjk)⟩
  cases hgl : cert.steps.getLast? with
  | none => simp [hgl] at hlast
  | some last =>
    rw [hgl] at hlast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlast
    have hpos : 0 < cert.steps.length := by
      cases hs_eq : cert.steps with
      | nil => exact absurd hs_eq hsteps_ne
      | cons _ _ => simp
    have hlast_idx : cert.steps.length - 1 < cert.steps.length := by omega
    have hlast_eq : cert.steps[cert.steps.length - 1]'hlast_idx = last := by
      have h1 : cert.steps.getLast? = cert.steps[cert.steps.length - 1]? := List.getLast?_eq_getElem?
      rw [hgl, List.getElem?_eq_getElem hlast_idx] at h1
      exact (Option.some.inj h1).symm
    have hsat := (hall cert.steps.length (cert.steps.length - 1) hlast_idx (by omega)).2
    rw [hlast_eq, hlast.1] at hsat
    exact satisfiesBvMask_weaken hsat hlast.2

-- ============================================================================
-- 4. Theory 4: Disjoint Memory Slice Framing (`SliceDisjointFrame`)
-- ============================================================================

structure SliceWindow where
  base : UInt64
  len : UInt64
  deriving DecidableEq, Repr

structure SliceDisjointFrameCert where
  writeSlice : SliceWindow
  frameSlice : SliceWindow
  subWrites : List SliceWindow
  deriving DecidableEq, Repr

def sliceNoOverflow (w : SliceWindow) : Prop :=
  w.base.toNat + w.len.toNat ≤ u64MaxNat

def addrInSlice (addr : UInt64) (w : SliceWindow) : Prop :=
  w.base.toNat ≤ addr.toNat ∧ addr.toNat < w.base.toNat + w.len.toNat

def writesOnlyInSlice (mem0 mem1 : UInt64 → UInt8) (w : SliceWindow) : Prop :=
  ∀ addr : UInt64, ¬addrInSlice addr w → mem1 addr = mem0 addr

def slicePreserved (mem0 mem1 : UInt64 → UInt8) (f : SliceWindow) : Prop :=
  ∀ addr : UInt64, addrInSlice addr f → mem1 addr = mem0 addr

def checkSliceNoOverflow (w : SliceWindow) : Bool :=
  decide (w.base.toNat + w.len.toNat ≤ u64MaxNat)

def checkSubWriteIn (writeSlice sw : SliceWindow) : Bool :=
  checkSliceNoOverflow sw &&
  (decide (sw.len.toNat = 0) ||
    (decide (writeSlice.base.toNat ≤ sw.base.toNat) &&
     decide (sw.base.toNat + sw.len.toNat ≤ writeSlice.base.toNat + writeSlice.len.toNat)))

def checkSliceDisjointFrame (cert : SliceDisjointFrameCert) : Bool :=
  checkSliceNoOverflow cert.writeSlice &&
  checkSliceNoOverflow cert.frameSlice &&
  (decide (cert.writeSlice.len.toNat = 0) ||
   decide (cert.frameSlice.len.toNat = 0) ||
   decide (cert.writeSlice.base.toNat + cert.writeSlice.len.toNat ≤ cert.frameSlice.base.toNat) ||
   decide (cert.frameSlice.base.toNat + cert.frameSlice.len.toNat ≤ cert.writeSlice.base.toNat)) &&
  cert.subWrites.all (checkSubWriteIn cert.writeSlice)

/-- Universal soundness of `SliceDisjointFrame`: non-overflow, empty intersection,
frame preservation for any write inside `writeSlice`, and containment + preservation
for every checked `subWrite`. -/
theorem checkSliceDisjointFrame_sound (cert : SliceDisjointFrameCert)
    (hchk : checkSliceDisjointFrame cert = true) :
    sliceNoOverflow cert.writeSlice ∧
    sliceNoOverflow cert.frameSlice ∧
    (∀ addr : UInt64, ¬(addrInSlice addr cert.writeSlice ∧ addrInSlice addr cert.frameSlice)) ∧
    (∀ mem0 mem1 : UInt64 → UInt8,
      writesOnlyInSlice mem0 mem1 cert.writeSlice → slicePreserved mem0 mem1 cert.frameSlice) ∧
    (∀ sw, sw ∈ cert.subWrites →
      sliceNoOverflow sw ∧
      (∀ mem0 mem1 : UInt64 → UInt8,
        writesOnlyInSlice mem0 mem1 sw → slicePreserved mem0 mem1 cert.frameSlice)) := by
  unfold checkSliceDisjointFrame checkSliceNoOverflow at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hw_no, hf_no⟩, hdisj⟩, hsubs⟩
  have hdisj_pt : ∀ addr : UInt64, ¬(addrInSlice addr cert.writeSlice ∧ addrInSlice addr cert.frameSlice) := by
    intro addr ⟨⟨hw1, hw2⟩, ⟨hf1, hf2⟩⟩
    rcases hdisj with ((h | h) | h) | h <;> omega
  refine ⟨hw_no, hf_no, hdisj_pt, ?_, ?_⟩
  · intro mem0 mem1 hwo addr hin
    exact hwo addr (fun hw => hdisj_pt addr ⟨hw, hin⟩)
  · intro sw hmem
    have hsw := hsubs sw hmem
    unfold checkSubWriteIn checkSliceNoOverflow at hsw
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsw
    refine ⟨hsw.1, ?_⟩
    intro mem0 mem1 hwo addr hfin
    apply hwo addr
    intro hswin
    have hwin : addrInSlice addr cert.writeSlice := by
      rcases hsw.2 with h0 | ⟨hb, he⟩
      · unfold addrInSlice at hswin; omega
      · unfold addrInSlice at hswin ⊢; omega
    exact hdisj_pt addr ⟨hwin, hfin⟩

-- ============================================================================
-- 5. Theory 5: Inductive Loop-Invariant Triple + Fuel Bound (`LoopInvInduct`)
-- ============================================================================

structure LoopInvInductCert where
  numVars : Nat
  domain : LiaVarDomain
  pre : List LiaConstraint
  inv : List LiaConstraint
  guard : List LiaConstraint
  notGuard : List LiaConstraint
  step : List LiaConstraint
  variantCoeffs : List Int
  variantConst : Int
  post : LiaConstraint
  baseCerts : List LiaFarkasCert
  stepCerts : List LiaFarkasCert
  variantNonNegCert : LiaFarkasCert
  variantDecreaseCert : LiaFarkasCert
  exitCert : LiaFarkasCert
  deriving DecidableEq, Repr

def loopVariantVal (coeffs : List Int) (c : Int) (env : List Int) : Int :=
  dotInt coeffs env + c

def padRightZeros (n : Nat) (cs : List Int) : List Int :=
  cs ++ List.replicate n 0

def padLeftZeros (n : Nat) (cs : List Int) : List Int :=
  List.replicate n 0 ++ cs

def liftStateConstraint (n : Nat) (c : LiaConstraint) : LiaConstraint :=
  { coeffs := padRightZeros n c.coeffs, rhs := c.rhs }

def liftNextConstraint (n : Nat) (c : LiaConstraint) : LiaConstraint :=
  { coeffs := padLeftZeros n c.coeffs, rhs := c.rhs }

def stepHypsOf (cert : LoopInvInductCert) : List LiaConstraint :=
  cert.inv.map (liftStateConstraint cert.numVars) ++
  cert.guard.map (liftStateConstraint cert.numVars) ++
  cert.step

def negVariantGoal (cert : LoopInvInductCert) : LiaConstraint :=
  { coeffs := cert.variantCoeffs.map (fun a => -a), rhs := cert.variantConst }

def diffVariantGoal (cert : LoopInvInductCert) : LiaConstraint :=
  { coeffs := cert.variantCoeffs.map (fun a => -a) ++ cert.variantCoeffs, rhs := -1 }

def checkBaseCertsGo (cert : LoopInvInductCert) : List LiaConstraint → List LiaFarkasCert → Bool
  | [], [] => true
  | invRow :: irs, bc :: bcs =>
    decide (bc.numVars = cert.numVars) &&
    decide (bc.domain = cert.domain) &&
    decide (bc.hyps = cert.pre) &&
    decide (bc.goal = invRow) &&
    checkLiaFarkas bc &&
    checkBaseCertsGo cert irs bcs
  | _, _ => false

def checkStepCertsGo (cert : LoopInvInductCert) (sHyps : List LiaConstraint) :
    List LiaConstraint → List LiaFarkasCert → Bool
  | [], [] => true
  | invRow :: irs, sc :: scs =>
    decide (sc.numVars = 2 * cert.numVars) &&
    decide (sc.domain = cert.domain) &&
    decide (sc.hyps = sHyps) &&
    decide (sc.goal = liftNextConstraint cert.numVars invRow) &&
    checkLiaFarkas sc &&
    checkStepCertsGo cert sHyps irs scs
  | _, _ => false

def checkLoopInvInduct (cert : LoopInvInductCert) : Bool :=
  let sHyps := stepHypsOf cert
  decide (0 < cert.numVars) &&
  !cert.inv.isEmpty &&
  decide (cert.variantCoeffs.length = cert.numVars) &&
  decide (cert.post.coeffs.length = cert.numVars) &&
  cert.inv.all (fun h => decide (h.coeffs.length = cert.numVars)) &&
  cert.guard.all (fun h => decide (h.coeffs.length = cert.numVars)) &&
  checkBaseCertsGo cert cert.inv cert.baseCerts &&
  checkStepCertsGo cert sHyps cert.inv cert.stepCerts &&
  decide (cert.variantNonNegCert.numVars = cert.numVars) &&
  decide (cert.variantNonNegCert.domain = cert.domain) &&
  decide (cert.variantNonNegCert.hyps = cert.inv ++ cert.guard) &&
  decide (cert.variantNonNegCert.goal = negVariantGoal cert) &&
  checkLiaFarkas cert.variantNonNegCert &&
  decide (cert.variantDecreaseCert.numVars = 2 * cert.numVars) &&
  decide (cert.variantDecreaseCert.domain = cert.domain) &&
  decide (cert.variantDecreaseCert.hyps = sHyps) &&
  decide (cert.variantDecreaseCert.goal = diffVariantGoal cert) &&
  checkLiaFarkas cert.variantDecreaseCert &&
  decide (cert.exitCert.numVars = cert.numVars) &&
  decide (cert.exitCert.domain = cert.domain) &&
  decide (cert.exitCert.hyps = cert.inv ++ cert.notGuard) &&
  decide (cert.exitCert.goal = cert.post) &&
  checkLiaFarkas cert.exitCert

/-- Inductive multi-step loop execution relation `LoopReachesExit`. -/
inductive LoopReachesExit (cert : LoopInvInductCert) : List Int → List Int → Nat → Prop where
  | done (s : List Int)
      (hng : liaSysHolds cert.numVars cert.notGuard s) :
      LoopReachesExit cert s s 0
  | step (s0 s1 sFinal : List Int) (k : Nat)
      (hs1_len : s1.length = cert.numVars)
      (hs1_dom : liaDomainOk cert.domain s1)
      (hguard : liaSysHolds cert.numVars cert.guard s0)
      (hstep : liaSysHolds (2 * cert.numVars) cert.step (s0 ++ s1))
      (hrest : LoopReachesExit cert s1 sFinal k) :
      LoopReachesExit cert s0 sFinal (k + 1)

private theorem dotInt_append_same_len (a b s0 s1 : List Int) (hlen : a.length = s0.length) :
    dotInt (a ++ b) (s0 ++ s1) = dotInt a s0 + dotInt b s1 := by
  induction a generalizing s0 with
  | nil =>
    cases s0 with
    | nil => simp [dotInt]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases s0 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, dotInt, ih ys hlen]
      omega

private theorem dotInt_replicate_zero (n : Nat) (xs : List Int) :
    dotInt (List.replicate n 0) xs = 0 := by
  induction n generalizing xs with
  | zero => simp [dotInt]
  | succ k ih =>
    cases xs with
    | nil => simp [dotInt]
    | cons y ys => simp [List.replicate_succ, dotInt, ih ys]

private theorem dotInt_map_neg (cs env : List Int) :
    dotInt (cs.map (fun a => -a)) env = -dotInt cs env := by
  induction cs generalizing env with
  | nil => simp [dotInt]
  | cons c cs' ih =>
    cases env with
    | nil => simp [dotInt]
    | cons x xs =>
      simp only [List.map_cons, dotInt, ih xs, Int.neg_mul]
      omega

private theorem liaDomainOk_append (domain : LiaVarDomain) (s0 s1 : List Int)
    (h0 : liaDomainOk domain s0) (h1 : liaDomainOk domain s1) :
    liaDomainOk domain (s0 ++ s1) := by
  cases domain with
  | nonNegU64 =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact h0 x h
    · exact h1 x h
  | signedInt => trivial

private theorem checkBaseCertsGo_sound {cert : LoopInvInductCert}
    {invs : List LiaConstraint} {bcs : List LiaFarkasCert}
    (hchk : checkBaseCertsGo cert invs bcs = true)
    {s : List Int} (hdom : liaDomainOk cert.domain s)
    (hpre : liaSysHolds cert.numVars cert.pre s) :
    ∀ r, r ∈ invs → liaConstraintHolds r s := by
  induction invs generalizing bcs with
  | nil => intro r hr; cases hr
  | cons invRow irs ih =>
    cases bcs with
    | nil => simp [checkBaseCertsGo] at hchk
    | cons bc bcs' =>
      simp only [checkBaseCertsGo, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hnum, hdom_eq⟩, hhyps_eq⟩, hgoal_eq⟩, hbc_ok⟩, hrest⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · have hsound := checkLiaFarkas_sound bc hbc_ok s (hdom_eq ▸ hdom)
          (by rw [hnum, hhyps_eq]; exact hpre)
        rwa [hgoal_eq] at hsound
      · exact ih hrest r hr'

private theorem checkStepCertsGo_sound {cert : LoopInvInductCert} {sHyps : List LiaConstraint}
    {invs : List LiaConstraint} {scs : List LiaFarkasCert}
    (hchk : checkStepCertsGo cert sHyps invs scs = true)
    {s0 s1 : List Int} (hs0_len : s0.length = cert.numVars)
    (hdom2 : liaDomainOk cert.domain (s0 ++ s1))
    (hsh : liaSysHolds (2 * cert.numVars) sHyps (s0 ++ s1)) :
    ∀ r, r ∈ invs → liaConstraintHolds r s1 := by
  induction invs generalizing scs with
  | nil => intro r hr; cases hr
  | cons invRow irs ih =>
    cases scs with
    | nil => simp [checkStepCertsGo] at hchk
    | cons sc scs' =>
      simp only [checkStepCertsGo, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hnum, hdom_eq⟩, hhyps_eq⟩, hgoal_eq⟩, hsc_ok⟩, hrest⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · have hsound := checkLiaFarkas_sound sc hsc_ok (s0 ++ s1) (hdom_eq ▸ hdom2)
          (by rw [hnum, hhyps_eq]; exact hsh)
        rw [hgoal_eq] at hsound
        unfold liaConstraintHolds liftNextConstraint padLeftZeros at hsound
        dsimp only at hsound
        rw [dotInt_append_same_len (List.replicate cert.numVars 0) r.coeffs s0 s1
            (by rw [List.length_replicate, hs0_len]),
            dotInt_replicate_zero, Int.zero_add] at hsound
        exact hsound
      · exact ih hrest r hr'

private theorem stepHyps_hold_of_parts (cert : LoopInvInductCert)
    (hinv_len : ∀ h, h ∈ cert.inv → h.coeffs.length = cert.numVars)
    (hguard_len : ∀ h, h ∈ cert.guard → h.coeffs.length = cert.numVars)
    {s0 s1 : List Int}
    (hinv : liaSysHolds cert.numVars cert.inv s0)
    (hguard : liaSysHolds cert.numVars cert.guard s0)
    (hstep : liaSysHolds (2 * cert.numVars) cert.step (s0 ++ s1)) :
    liaSysHolds (2 * cert.numVars) (stepHypsOf cert) (s0 ++ s1) := by
  refine ⟨hstep.1, ?_⟩
  intro h hmem
  unfold stepHypsOf at hmem
  rcases List.mem_append.mp hmem with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨r, hr, rfl⟩
      unfold liaConstraintHolds liftStateConstraint padRightZeros
      rw [dotInt_append_same_len r.coeffs (List.replicate cert.numVars 0) s0 s1
          (by rw [hinv_len r hr, hinv.1]),
          dotInt_replicate_zero, Int.add_zero]
      exact hinv.2 r hr
    · rcases List.mem_map.mp h2 with ⟨r, hr, rfl⟩
      unfold liaConstraintHolds liftStateConstraint padRightZeros
      rw [dotInt_append_same_len r.coeffs (List.replicate cert.numVars 0) s0 s1
          (by rw [hguard_len r hr, hguard.1]),
          dotInt_replicate_zero, Int.add_zero]
      exact hguard.2 r hr
  · exact hstep.2 h h3

/-- Universal soundness of `LoopInvInduct`: proves Base, Preservation, Exit, multi-step
inductive postcondition, AND explicit finite termination fuel bound `steps ≤ V(s0) + 1`. -/
theorem checkLoopInvInduct_sound (cert : LoopInvInductCert)
    (hchk : checkLoopInvInduct cert = true)
    (s0 sFinal : List Int) (steps : Nat)
    (hdom0 : liaDomainOk cert.domain s0)
    (hpre0 : liaSysHolds cert.numVars cert.pre s0)
    (hrun : LoopReachesExit cert s0 sFinal steps) :
    liaSysHolds cert.numVars cert.inv sFinal ∧
    liaConstraintHolds cert.post sFinal ∧
    (0 < steps → (steps : Int) ≤ loopVariantVal cert.variantCoeffs cert.variantConst s0 + 1) := by
  unfold checkLoopInvInduct at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hv_len⟩, _⟩, hinv_len⟩, hguard_len⟩, hbase⟩, hstepc⟩,
      hvn_num⟩, hvn_dom⟩, hvn_hyps⟩, hvn_goal⟩, hvn_ok⟩,
      hvd_num⟩, hvd_dom⟩, hvd_hyps⟩, hvd_goal⟩, hvd_ok⟩,
      hex_num⟩, hex_dom⟩, hex_hyps⟩, hex_goal⟩, hex_ok⟩
  have hbase_inv : liaSysHolds cert.numVars cert.inv s0 :=
    ⟨hpre0.1, checkBaseCertsGo_sound hbase hdom0 hpre0⟩
  have hind : ∀ {a b : List Int} {k : Nat},
      liaDomainOk cert.domain a →
      liaSysHolds cert.numVars cert.inv a →
      LoopReachesExit cert a b k →
      liaSysHolds cert.numVars cert.inv b ∧
      liaConstraintHolds cert.post b ∧
      (0 < k → (k : Int) ≤ loopVariantVal cert.variantCoeffs cert.variantConst a + 1) := by
    intro a b k hda hia hr
    induction hr with
    | done s hng =>
      have hconcat : liaSysHolds cert.numVars (cert.inv ++ cert.notGuard) s := by
        refine ⟨hia.1, ?_⟩
        intro r hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hia.2 r h1
        · exact hng.2 r h2
      have hpost := checkLiaFarkas_sound cert.exitCert hex_ok s (hex_dom ▸ hda)
        (by rw [hex_num, hex_hyps]; exact hconcat)
      rw [hex_goal] at hpost
      exact ⟨hia, hpost, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
    | step s0' s1' sF' k' hs1_len hs1_dom hguard' hstep' _ ih =>
      have hdom2 : liaDomainOk cert.domain (s0' ++ s1') := liaDomainOk_append cert.domain s0' s1' hda hs1_dom
      have hsh := stepHyps_hold_of_parts cert hinv_len hguard_len hia hguard' hstep'
      have hinv1 : liaSysHolds cert.numVars cert.inv s1' :=
        ⟨hs1_len, checkStepCertsGo_sound hstepc hia.1 hdom2 hsh⟩
      -- Fuel non-negativity at `s0'`
      have hig : liaSysHolds cert.numVars (cert.inv ++ cert.guard) s0' := by
        refine ⟨hia.1, ?_⟩
        intro r hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hia.2 r h1
        · exact hguard'.2 r h2
      have hvn := checkLiaFarkas_sound cert.variantNonNegCert hvn_ok s0' (hvn_dom ▸ hda)
        (by rw [hvn_num, hvn_hyps]; exact hig)
      rw [hvn_goal] at hvn
      unfold liaConstraintHolds negVariantGoal at hvn
      dsimp only at hvn
      rw [dotInt_map_neg] at hvn
      have hv0_nonneg : 0 ≤ loopVariantVal cert.variantCoeffs cert.variantConst s0' := by
        unfold loopVariantVal; omega
      -- Fuel strict decrease on `(s0', s1')`
      have hvd := checkLiaFarkas_sound cert.variantDecreaseCert hvd_ok (s0' ++ s1') (hvd_dom ▸ hdom2)
        (by rw [hvd_num, hvd_hyps]; exact hsh)
      rw [hvd_goal] at hvd
      unfold liaConstraintHolds diffVariantGoal at hvd
      dsimp only at hvd
      rw [dotInt_append_same_len (cert.variantCoeffs.map (fun a => -a)) cert.variantCoeffs s0' s1'
          (by rw [List.length_map, hv_len, hia.1]),
          dotInt_map_neg] at hvd
      have hv_dec : loopVariantVal cert.variantCoeffs cert.variantConst s1'
          ≤ loopVariantVal cert.variantCoeffs cert.variantConst s0' - 1 := by
        unfold loopVariantVal; omega
      have ⟨hinvF, hpostF, hbound1⟩ := ih hs1_dom hinv1
      refine ⟨hinvF, hpostF, ?_⟩
      intro _
      cases k' with
      | zero => omega
      | succ k'' =>
        have hk1 := hbound1 (Nat.succ_pos k'')
        omega
  exact hind hdom0 hbase_inv hrun

-- ============================================================================
-- 6. Unified `FastVcCert` & `FastVcBundle` Calculus
-- ============================================================================

inductive FastVcCert where
  | intervalBitmask (c : IntervalBitmaskCert)
  | liaFarkas (c : LiaFarkasCert)
  | bvCongruence (c : BvCongruenceCert)
  | sliceDisjointFrame (c : SliceDisjointFrameCert)
  | loopInvInduct (c : LoopInvInductCert)
  deriving DecidableEq, Repr

def checkFastVcCert : FastVcCert → Bool
  | .intervalBitmask c => checkIntervalBitmask c
  | .liaFarkas c => checkLiaFarkas c
  | .bvCongruence c => checkBvCongruence c
  | .sliceDisjointFrame c => checkSliceDisjointFrame c
  | .loopInvInduct c => checkLoopInvInduct c

def fastVcCertValid : FastVcCert → Prop
  | .intervalBitmask c =>
    ∀ env, rangeHypsHold c.numVars c.hyps env →
      satisfiesRange (evalRangeExpr c.exprs env c.goalExprId) c.goalFact
  | .liaFarkas c =>
    ∀ env, liaDomainOk c.domain env → liaSysHolds c.numVars c.hyps env →
      liaConstraintHolds c.goal env
  | .bvCongruence c =>
    ∀ env, bvHypsHold c.numVars c.hyps env →
      satisfiesBvMask (evalBvExpr c.exprs env c.goalExprId) c.goalFact
  | .sliceDisjointFrame c =>
    sliceNoOverflow c.writeSlice ∧
    sliceNoOverflow c.frameSlice ∧
    (∀ addr : UInt64, ¬(addrInSlice addr c.writeSlice ∧ addrInSlice addr c.frameSlice)) ∧
    (∀ mem0 mem1 : UInt64 → UInt8,
      writesOnlyInSlice mem0 mem1 c.writeSlice → slicePreserved mem0 mem1 c.frameSlice) ∧
    (∀ sw, sw ∈ c.subWrites →
      sliceNoOverflow sw ∧
      (∀ mem0 mem1 : UInt64 → UInt8,
        writesOnlyInSlice mem0 mem1 sw → slicePreserved mem0 mem1 c.frameSlice))
  | .loopInvInduct c =>
    ∀ s0 sFinal steps, liaDomainOk c.domain s0 → liaSysHolds c.numVars c.pre s0 →
      LoopReachesExit c s0 sFinal steps →
      liaSysHolds c.numVars c.inv sFinal ∧
      liaConstraintHolds c.post sFinal ∧
      (0 < steps → (steps : Int) ≤ loopVariantVal c.variantCoeffs c.variantConst s0 + 1)

theorem checkFastVcCert_sound (cert : FastVcCert) (h : checkFastVcCert cert = true) :
    fastVcCertValid cert := by
  cases cert with
  | intervalBitmask c => exact checkIntervalBitmask_sound c h
  | liaFarkas c => exact checkLiaFarkas_sound c h
  | bvCongruence c => exact checkBvCongruence_sound c h
  | sliceDisjointFrame c => exact checkSliceDisjointFrame_sound c h
  | loopInvInduct c => exact checkLoopInvInduct_sound c h

structure FastVcBundle where
  certs : List FastVcCert
  deriving DecidableEq, Repr

def checkFastVcBundle (bundle : FastVcBundle) : Bool :=
  !bundle.certs.isEmpty && bundle.certs.all checkFastVcCert

/-- Universal soundness of an entire `FastVcBundle`: if `checkFastVcBundle bundle = true`,
then every certificate in the bundle is semantically valid. -/
theorem checkFastVcBundle_sound (bundle : FastVcBundle)
    (h : checkFastVcBundle bundle = true) :
    bundle.certs ≠ [] ∧ ∀ c, c ∈ bundle.certs → fastVcCertValid c := by
  unfold checkFastVcBundle at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
  exact ⟨h.1, fun c hc => checkFastVcCert_sound c (h.2 c hc)⟩

-- ============================================================================
-- 7. Fail-Closed Negative Counterexamples (Pure Kernel Reduction)
-- ============================================================================

/-- Negative control 1: a forged negative Farkas weight (`-1`) MUST be rejected fail-closed. -/
theorem neg_liaFarkas_negative_weight :
    checkLiaFarkas
      { numVars := 1
        domain := .nonNegU64
        hyps := [{ coeffs := [-1], rhs := -10 }]
        goal := { coeffs := [1], rhs := 10 }
        multipliers := [-1]
        scale := 1 } = false := by
  decide

/-- Negative control 2: overflowing `u64` interval addition (`UInt64.MAX + 1`) MUST be rejected. -/
theorem neg_intervalBitmask_overflow_add :
    checkIntervalBitmask
      { numVars := 1
        exprs := [.var 0, .const 1, .add 0 1]
        hyps := [{ varIdx := 0, fact := { lo := 0, hi := 0xffffffffffffffff, mustZero := 0, mustOne := 0 } }]
        goalExprId := 2
        goalFact := { lo := 1, hi := 0xffffffffffffffff, mustZero := 0, mustOne := 0 }
        steps := [
          { exprId := 0, fact := { lo := 0, hi := 0xffffffffffffffff, mustZero := 0, mustOne := 0 }, rule := .hyp 0 },
          { exprId := 1, fact := { lo := 1, hi := 1, mustZero := ~~~(1 : UInt64), mustOne := 1 }, rule := .constVal },
          { exprId := 2, fact := { lo := 1, hi := 0xffffffffffffffff, mustZero := 0, mustOne := 0 },
            rule := .addNoOverflow 0 1 0 }
        ] } = false := by
  decide

/-- Negative control 3: invalid `BvMaskFact` (`val` has a bit set outside `mask`) MUST be rejected. -/
theorem neg_bvCongruence_invalid_mask :
    checkBvCongruence
      { numVars := 1
        exprs := [.var 0]
        hyps := [{ varIdx := 0, fact := { mask := 0x7, val := 0xf } }]
        goalExprId := 0
        goalFact := { mask := 0x7, val := 0xf }
        steps := [{ exprId := 0, fact := { mask := 0x7, val := 0xf }, rule := .hyp 0 }] } = false := by
  decide

/-- Negative control 4: overlapping memory slices `[0x1000, 0x1040)` and `[0x1020, 0x1060)` MUST be rejected. -/
theorem neg_sliceDisjointFrame_overlap :
    checkSliceDisjointFrame
      { writeSlice := { base := 0x1000, len := 0x40 }
        frameSlice := { base := 0x1020, len := 0x40 }
        subWrites := [] } = false := by
  decide

/-- Negative control 5: overflowing `u64` slice bound `[UInt64.MAX - 4, +8)` MUST be rejected. -/
theorem neg_sliceDisjointFrame_u64_overflow :
    checkSliceDisjointFrame
      { writeSlice := { base := 0xfffffffffffffffb, len := 8 }
        frameSlice := { base := 0x1000, len := 0x40 }
        subWrites := [] } = false := by
  decide

/-- Negative control 6: broken loop inductive step (`i' = i + 2` does not preserve `i ≤ len`) MUST be rejected. -/
theorem neg_loopInvInduct_broken_step :
    let pre : List LiaConstraint := [{ coeffs := [1, 0], rhs := 0 }, { coeffs := [-1, 0], rhs := 0 }]
    let inv : List LiaConstraint := [{ coeffs := [1, -1], rhs := 0 }]
    let guard : List LiaConstraint := [{ coeffs := [1, -1], rhs := -1 }]
    let notGuard : List LiaConstraint := [{ coeffs := [-1, 1], rhs := 0 }]
    let stepBroken : List LiaConstraint := [
      { coeffs := [-1, 0, 1, 0], rhs := 2 },
      { coeffs := [1, 0, -1, 0], rhs := -2 },
      { coeffs := [0, -1, 0, 1], rhs := 0 },
      { coeffs := [0, 1, 0, -1], rhs := 0 }
    ]
    let sHyps := inv.map (liftStateConstraint 2) ++ guard.map (liftStateConstraint 2) ++ stepBroken
    let baseC : LiaFarkasCert := {
      numVars := 2, domain := .nonNegU64, hyps := pre,
      goal := { coeffs := [1, -1], rhs := 0 }, multipliers := [1, 0], scale := 1
    }
    let brokenStepC : LiaFarkasCert := {
      numVars := 4, domain := .nonNegU64, hyps := sHyps,
      goal := { coeffs := [0, 0, 1, -1], rhs := 0 }, multipliers := [0, 1, 1, 0, 0, 1], scale := 1
    }
    let vnC : LiaFarkasCert := {
      numVars := 2, domain := .nonNegU64, hyps := inv ++ guard,
      goal := { coeffs := [1, -1], rhs := 0 }, multipliers := [1, 0], scale := 1
    }
    let vdC : LiaFarkasCert := {
      numVars := 4, domain := .nonNegU64, hyps := sHyps,
      goal := { coeffs := [1, -1, -1, 1], rhs := -1 }, multipliers := [0, 0, 0, 1, 1, 0], scale := 1
    }
    let exitC : LiaFarkasCert := {
      numVars := 2, domain := .nonNegU64, hyps := inv ++ notGuard,
      goal := { coeffs := [1, -1], rhs := 0 }, multipliers := [1, 0], scale := 1
    }
    checkLoopInvInduct
      { numVars := 2
        domain := .nonNegU64
        pre := pre
        inv := inv
        guard := guard
        notGuard := notGuard
        step := stepBroken
        variantCoeffs := [-1, 1]
        variantConst := 0
        post := { coeffs := [1, -1], rhs := 0 }
        baseCerts := [baseC]
        stepCerts := [brokenStepC]
        variantNonNegCert := vnC
        variantDecreaseCert := vdC
        exitCert := exitC } = false := by
  decide

end NobleFastVcSound
