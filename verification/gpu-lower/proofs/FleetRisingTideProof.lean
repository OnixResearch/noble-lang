/-!
# FleetRisingTideProof — Machine-Checked Lean 4 Proof for `rising_tide_promotion_gate.nssa`

Formalizes the Rising Tide Provenance Promotion Gate kernel
(`kernels/fleet/rising_tide_promotion_gate.nssa`) over its exact 6-register C-ABI
(`required_mask`, `verified_mask`, `substituted_mask`, `stale_mask`, `empty_non_claims`,
`hardware_override`) and proves exact fail-closed admission soundness & completeness,
anti-substitution invariance (even under break-glass), mandatory non-empty `non_claims`
(even under break-glass), stale-receipt rejection, empty-requirement fail-closed denial,
missing-provenance denial, and exhaustive decision-code range with zero `sorry`, zero
`axiom`, zero `native_decide`, and zero `bv_decide`.

Decision codes (exact match to `kernels/fleet/rising_tide_promotion_gate.nssa`):
- `0`  : `ALLOW`
- `-6` : `E_INVALID_FLAG` (`empty_non_claims > 1 ∨ hardware_override > 1`, fail-closed)
- `-4` : `E_EMPTY_NON_CLAIMS` (`empty_non_claims = 1`, forbidden even on break-glass)
- `-2` : `E_PROVENANCE_SUBSTITUTION` (`substituted_mask ≠ 0`, forbidden even on break-glass)
- `-3` : `E_STALE_RECEIPT` (`stale_mask ≠ 0` without hardware override)
- `-5` : `E_EMPTY_REQUIRED_MASK` (`required_mask = 0` without hardware override, fail-closed)
- `-1` : `E_MISSING_REQUIRED_PROVENANCE` (`(verified_mask &&& required_mask) ≠ required_mask`)

## Scope (audit L1/L2, 2026-12-20)

The `eval…` function below is a hand-written Lean model of the `.nssa` kernel. Nothing in
Lean connects it to the `.nssa` program, the StoreWorld semantics or either ISA's bytes; the
model/kernel correspondence is differential-test evidence only. The laws are input validation
over the six register arguments the caller supplies (the required, verified, substituted and
stale masks, the non-claims flag and the hardware override); a provenance claim needs a
composition theorem with whatever computes those masks.
-/

namespace FleetRisingTideProof

/-- Exact 6-register `u64` ABI input for `rising_tide_promotion_gate`. -/
structure PromotionGateInput where
  required_mask : UInt64
  verified_mask : UInt64
  substituted_mask : UInt64
  stale_mask : UInt64
  empty_non_claims : UInt64
  hardware_override : UInt64
  deriving DecidableEq, Repr

/-- Hand-written model of `kernels/fleet/rising_tide_promotion_gate.nssa` (not linked to its bytes).
Uses propositional `=` / `≠` so the compiled kernel term avoids `Lean.Syntax` /
`BEq` auto-params and replays purely inside `#![no_std]` `NoStdLeanKernel`. -/
def evalPromotionGate (inp : PromotionGateInput) : Int :=
  if ¬ (inp.empty_non_claims ≤ 1 ∧ inp.hardware_override ≤ 1) then
    -6
  else if inp.empty_non_claims ≠ 0 then
    -4
  else if inp.substituted_mask ≠ 0 then
    -2
  else if inp.hardware_override = 1 then
    0
  else if inp.stale_mask ≠ 0 then
    -3
  else if inp.required_mask = 0 then
    -5
  else if (inp.verified_mask &&& inp.required_mask) ≠ inp.required_mask then
    -1
  else
    0

private theorem ite_pos {p : Prop} [d : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

private theorem ite_neg {p : Prop} [d : Decidable p] {a b : α} (hnp : ¬ p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

private theorem ite_neg_eq_zero {p : Prop} [d : Decidable p] {k : Int} {rest : Int}
    (hk : k ≠ 0) (h : (if p then k else rest) = 0) : ¬ p ∧ rest = 0 := by
  cases d with
  | isTrue _ => exact absurd h hk
  | isFalse hnp => exact ⟨hnp, h⟩

private theorem uint64_eq_zero_of_le_one_ne_one {x : UInt64} (hle : x ≤ 1) (hne : x ≠ 1) : x = 0 := by
  cases x with | ofBitVec xb =>
  cases xb with | ofFin xf =>
  cases xf with | mk n hlt =>
  have hleNat : n ≤ 1 := hle
  have hneNat : n ≠ 1 := by
    intro h1
    apply hne
    subst h1
    rfl
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact absurd rfl hneNat
    | succ m => exact absurd (Nat.le_of_succ_le_succ hleNat) (Nat.not_succ_le_zero m)

/-- Exact soundness & completeness characterization of `rising_tide_promotion_gate`:
a promotion is admitted (`= 0`) if and only if:
1. `empty_non_claims = 0` (rejecting both `1` and invalid `≥ 2`, even on break-glass), AND
2. `substituted_mask = 0` (even on break-glass), AND
3. EITHER `hardware_override = 1` OR (`hardware_override = 0 ∧ stale_mask = 0 ∧
   required_mask ≠ 0 ∧ (verified_mask &&& required_mask) = required_mask`). -/
theorem promotion_gate_admitted_sound (inp : PromotionGateInput) :
    evalPromotionGate inp = 0 ↔
      inp.empty_non_claims = 0 ∧
      inp.substituted_mask = 0 ∧
      (inp.hardware_override = 1 ∨
        (inp.hardware_override = 0 ∧
         inp.stale_mask = 0 ∧
         inp.required_mask ≠ 0 ∧
         (inp.verified_mask &&& inp.required_mask) = inp.required_mask)) := by
  constructor
  · intro h
    unfold evalPromotionGate at h
    have ⟨hFlags, h⟩ := ite_neg_eq_zero (by decide) h
    have hFlagsOk : inp.empty_non_claims ≤ 1 ∧ inp.hardware_override ≤ 1 := Decidable.of_not_not hFlags
    have ⟨hNc, h⟩ := ite_neg_eq_zero (by decide) h
    have ⟨hSub, h⟩ := ite_neg_eq_zero (by decide) h
    have hNcEq : inp.empty_non_claims = 0 := Decidable.of_not_not hNc
    have hSubEq : inp.substituted_mask = 0 := Decidable.of_not_not hSub
    by_cases hOv : inp.hardware_override = 1
    · exact ⟨hNcEq, hSubEq, Or.inl hOv⟩
    · rw [ite_neg hOv] at h
      have hOvZero : inp.hardware_override = 0 := uint64_eq_zero_of_le_one_ne_one hFlagsOk.2 hOv
      have ⟨hStale, h⟩ := ite_neg_eq_zero (by decide) h
      have ⟨hReq, h⟩ := ite_neg_eq_zero (by decide) h
      have ⟨hCov, _⟩ := ite_neg_eq_zero (by decide) h
      exact ⟨hNcEq, hSubEq, Or.inr ⟨hOvZero, Decidable.of_not_not hStale, hReq, Decidable.of_not_not hCov⟩⟩
  · intro ⟨hNcEq, hSubEq, hBranch⟩
    unfold evalPromotionGate
    have hNcLe : inp.empty_non_claims ≤ 1 := by rw [hNcEq]; decide
    rcases hBranch with hOv | ⟨hOvZero, hStaleEq, hReqNe, hCovEq⟩
    · have hOvLe : inp.hardware_override ≤ 1 := by rw [hOv]; decide
      rw [ite_neg (fun h => h ⟨hNcLe, hOvLe⟩)]
      rw [ite_neg (fun h => h hNcEq)]
      rw [ite_neg (fun h => h hSubEq)]
      exact ite_pos hOv
    · have hOvLe : inp.hardware_override ≤ 1 := by rw [hOvZero]; decide
      have hOvNe : inp.hardware_override ≠ 1 := by rw [hOvZero]; decide
      rw [ite_neg (fun h => h ⟨hNcLe, hOvLe⟩)]
      rw [ite_neg (fun h => h hNcEq)]
      rw [ite_neg (fun h => h hSubEq)]
      rw [ite_neg hOvNe]
      rw [ite_neg (fun h => h hStaleEq)]
      rw [ite_neg hReqNe]
      rw [ite_neg (fun h => h hCovEq)]

/-- Law 0: Invalid non-boolean flag values (`empty_non_claims > 1` or `hardware_override > 1`)
are ALWAYS denied fail-closed with `-6`. -/
theorem promotion_gate_invalid_flag_always_denied (inp : PromotionGateInput)
    (hBad : ¬ (inp.empty_non_claims ≤ 1 ∧ inp.hardware_override ≤ 1)) :
    evalPromotionGate inp = -6 := by
  unfold evalPromotionGate
  exact ite_pos hBad

/-- Law 1: Empty `non_claims` (`= 1`) with valid boolean flags is ALWAYS denied with `-4`,
even when `hardware_override = 1`. -/
theorem promotion_gate_empty_non_claims_always_denied (inp : PromotionGateInput)
    (hFlags : inp.empty_non_claims ≤ 1 ∧ inp.hardware_override ≤ 1)
    (hNc : inp.empty_non_claims ≠ 0) :
    evalPromotionGate inp = -4 := by
  unfold evalPromotionGate
  rw [ite_neg (fun h => h hFlags)]
  exact ite_pos hNc

/-- Law 2: Provenance substitution is ALWAYS denied with `-2` whenever `empty_non_claims = 0`
and `hardware_override ≤ 1`, even when `hardware_override = 1`. -/
theorem promotion_gate_substitution_always_denied (inp : PromotionGateInput)
    (hNc : inp.empty_non_claims = 0)
    (hOvLe : inp.hardware_override ≤ 1)
    (hSub : inp.substituted_mask ≠ 0) :
    evalPromotionGate inp = -2 := by
  unfold evalPromotionGate
  have hNcLe : inp.empty_non_claims ≤ 1 := by rw [hNc]; decide
  rw [ite_neg (fun h => h ⟨hNcLe, hOvLe⟩)]
  rw [ite_neg (fun h => h hNc)]
  exact ite_pos hSub

/-- Law 3: Explicit hardware break-glass (`hardware_override = 1`) admits ONLY when
`empty_non_claims = 0` and `substituted_mask = 0`. -/
theorem promotion_gate_override_admits_iff_clean (inp : PromotionGateInput)
    (hOv : inp.hardware_override = 1) :
    evalPromotionGate inp = 0 ↔
      inp.empty_non_claims = 0 ∧ inp.substituted_mask = 0 := by
  rw [promotion_gate_admitted_sound]
  exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, Or.inl hOv⟩⟩

/-- Law 4: Stale receipt is denied with `-3` whenever `empty_non_claims = 0`,
`substituted_mask = 0`, and `hardware_override = 0`. -/
theorem promotion_gate_stale_denied_without_override (inp : PromotionGateInput)
    (hNc : inp.empty_non_claims = 0)
    (hSub : inp.substituted_mask = 0)
    (hNoOv : inp.hardware_override = 0)
    (hStale : inp.stale_mask ≠ 0) :
    evalPromotionGate inp = -3 := by
  unfold evalPromotionGate
  have hNcLe : inp.empty_non_claims ≤ 1 := by rw [hNc]; decide
  have hOvLe : inp.hardware_override ≤ 1 := by rw [hNoOv]; decide
  have hOvNe : inp.hardware_override ≠ 1 := by rw [hNoOv]; decide
  rw [ite_neg (fun h => h ⟨hNcLe, hOvLe⟩)]
  rw [ite_neg (fun h => h hNc)]
  rw [ite_neg (fun h => h hSub)]
  rw [ite_neg hOvNe]
  exact ite_pos hStale

/-- Law 5: Empty `required_mask` fails closed with `-5` without break-glass. -/
theorem promotion_gate_empty_required_fail_closed (inp : PromotionGateInput)
    (hNc : inp.empty_non_claims = 0)
    (hSub : inp.substituted_mask = 0)
    (hNoOv : inp.hardware_override = 0)
    (hStale : inp.stale_mask = 0)
    (hReq : inp.required_mask = 0) :
    evalPromotionGate inp = -5 := by
  unfold evalPromotionGate
  have hNcLe : inp.empty_non_claims ≤ 1 := by rw [hNc]; decide
  have hOvLe : inp.hardware_override ≤ 1 := by rw [hNoOv]; decide
  have hOvNe : inp.hardware_override ≠ 1 := by rw [hNoOv]; decide
  rw [ite_neg (fun h => h ⟨hNcLe, hOvLe⟩)]
  rw [ite_neg (fun h => h hNc)]
  rw [ite_neg (fun h => h hSub)]
  rw [ite_neg hOvNe]
  rw [ite_neg (fun h => h hStale)]
  exact ite_pos hReq

/-- Law 6: Missing required provenance bit fails closed with `-1` without break-glass. -/
theorem promotion_gate_missing_provenance_denied (inp : PromotionGateInput)
    (hNc : inp.empty_non_claims = 0)
    (hSub : inp.substituted_mask = 0)
    (hNoOv : inp.hardware_override = 0)
    (hStale : inp.stale_mask = 0)
    (hReq : inp.required_mask ≠ 0)
    (hMissing : (inp.verified_mask &&& inp.required_mask) ≠ inp.required_mask) :
    evalPromotionGate inp = -1 := by
  unfold evalPromotionGate
  have hNcLe : inp.empty_non_claims ≤ 1 := by rw [hNc]; decide
  have hOvLe : inp.hardware_override ≤ 1 := by rw [hNoOv]; decide
  have hOvNe : inp.hardware_override ≠ 1 := by rw [hNoOv]; decide
  rw [ite_neg (fun h => h ⟨hNcLe, hOvLe⟩)]
  rw [ite_neg (fun h => h hNc)]
  rw [ite_neg (fun h => h hSub)]
  rw [ite_neg hOvNe]
  rw [ite_neg (fun h => h hStale)]
  rw [ite_neg hReq]
  exact ite_pos hMissing

/-- Exhaustive decision-code range: `evalPromotionGate` only ever returns one of
`{0, -1, -2, -3, -4, -5, -6}`. -/
theorem promotion_gate_return_code_exhaustive (inp : PromotionGateInput) :
    evalPromotionGate inp = 0 ∨
    evalPromotionGate inp = -1 ∨
    evalPromotionGate inp = -2 ∨
    evalPromotionGate inp = -3 ∨
    evalPromotionGate inp = -4 ∨
    evalPromotionGate inp = -5 ∨
    evalPromotionGate inp = -6 := by
  unfold evalPromotionGate
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · split
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · split
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · split
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl

/-- Non-vacuity witness 1: normal full-provenance promotion is admitted (`= 0`). -/
theorem promotion_gate_non_vacuous_normal :
    ∃ inp : PromotionGateInput, evalPromotionGate inp = 0 :=
  ⟨{ required_mask := 0x3F
     verified_mask := 0x3F
     substituted_mask := 0
     stale_mask := 0
     empty_non_claims := 0
     hardware_override := 0 }, rfl⟩

/-- Non-vacuity witness 2: clean hardware-signed break-glass override is admitted (`= 0`). -/
theorem promotion_gate_non_vacuous_override :
    ∃ inp : PromotionGateInput, evalPromotionGate inp = 0 :=
  ⟨{ required_mask := 0x3F
     verified_mask := 0
     substituted_mask := 0
     stale_mask := 1
     empty_non_claims := 0
     hardware_override := 1 }, rfl⟩

#print axioms promotion_gate_admitted_sound
#print axioms promotion_gate_invalid_flag_always_denied
#print axioms promotion_gate_empty_non_claims_always_denied
#print axioms promotion_gate_substitution_always_denied
#print axioms promotion_gate_override_admits_iff_clean
#print axioms promotion_gate_stale_denied_without_override
#print axioms promotion_gate_empty_required_fail_closed
#print axioms promotion_gate_missing_provenance_denied
#print axioms promotion_gate_return_code_exhaustive
#print axioms promotion_gate_non_vacuous_normal
#print axioms promotion_gate_non_vacuous_override

end FleetRisingTideProof
