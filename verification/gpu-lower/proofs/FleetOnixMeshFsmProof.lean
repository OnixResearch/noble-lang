/-!
# FleetOnixMeshFsmProof — Machine-Checked Lean 4 Proof for `onix_mesh_drop_fsm.nssa`

Formalizes the Onix Mesh Drop transfer finite state machine transition gate
(`kernels/fleet/onix_mesh_drop_fsm.nssa`) and proves exact legal transition set,
terminal-state absorption, out-of-range fail-closed behavior, and strict DAG acyclicity
with zero `sorry`, zero `axiom`, zero `native_decide`, and zero `bv_decide`.

State encoding:
- `0` : `Offered`   -> legal next states: `{1 (Accepted), 4 (Declined), 5 (Failed)}`
- `1` : `Accepted`  -> legal next states: `{2 (Transferring), 5 (Failed)}`
- `2` : `Transferring` -> legal next states: `{3 (Verified), 5 (Failed)}`
- `3` : `Verified`  -> terminal (absorbing, zero outgoing transitions)
- `4` : `Declined`  -> terminal (absorbing, zero outgoing transitions)
- `5` : `Failed`    -> terminal (absorbing, zero outgoing transitions)
- any other integer -> out of range (fail-closed `0`)

## Scope (audit L1/L2, 2026-12-20)

The `eval…` function below is a hand-written Lean model of the `.nssa` kernel. Nothing in
Lean connects it to the `.nssa` program, the StoreWorld semantics or either ISA's bytes; the
model/kernel correspondence is differential-test evidence only. The laws are input validation
over request fields the caller supplies (signature flags, shard IDs, clocks, nonces, digests,
channel counts); a security claim about what those fields measure needs a composition theorem
with whatever produces them.
-/

namespace FleetOnixMeshFsmProof

/-- Hand-written model (not linked to its bytes) of `onix_mesh_drop_transition` in
`kernels/fleet/onix_mesh_drop_fsm.nssa`. Returns `1` iff `(from_s, to_s)` is a legal
FSM edge, and `0` otherwise.
Uses propositional `=` / `∨` so the kernel term avoids `Int.instLinearOrderPackage` /
`Lean.Syntax` auto-params and replays purely inside `#![no_std]` `NoStdLeanKernel`. -/
def dropTransition (from_s to_s : Int) : Int :=
  if from_s = 0 then
    if to_s = 1 ∨ to_s = 4 ∨ to_s = 5 then 1 else 0
  else if from_s = 1 then
    if to_s = 2 ∨ to_s = 5 then 1 else 0
  else if from_s = 2 then
    if to_s = 3 ∨ to_s = 5 then 1 else 0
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

private theorem ite_zero_one_eq_one_iff {p : Prop} [d : Decidable p] :
    (if p then (1 : Int) else 0) = 1 ↔ p := by
  cases d with
  | isTrue hp => exact ⟨fun _ => hp, fun _ => rfl⟩
  | isFalse hnp =>
    exact ⟨fun h => absurd (show (0 : Int) = 1 from h) (by decide), fun hp => absurd hp hnp⟩

/-- Exact characterization of all legal Onix Mesh Drop FSM transitions. -/
theorem drop_transition_exact_legal_set (from_s to_s : Int) :
    dropTransition from_s to_s = 1 ↔
      (from_s = 0 ∧ (to_s = 1 ∨ to_s = 4 ∨ to_s = 5)) ∨
      (from_s = 1 ∧ (to_s = 2 ∨ to_s = 5)) ∨
      (from_s = 2 ∧ (to_s = 3 ∨ to_s = 5)) := by
  unfold dropTransition
  by_cases h0 : from_s = 0
  · rw [ite_pos h0, ite_zero_one_eq_one_iff]
    constructor
    · intro hTo
      exact Or.inl ⟨h0, hTo⟩
    · intro hDisj
      rcases hDisj with ⟨_, hTo⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hTo
      · exact absurd (h0.symm.trans h1) (by decide)
      · exact absurd (h0.symm.trans h2) (by decide)
  · rw [ite_neg h0]
    by_cases h1 : from_s = 1
    · rw [ite_pos h1, ite_zero_one_eq_one_iff]
      constructor
      · intro hTo
        exact Or.inr (Or.inl ⟨h1, hTo⟩)
      · intro hDisj
        rcases hDisj with ⟨h0', _⟩ | ⟨_, hTo⟩ | ⟨h2, _⟩
        · exact absurd h0' h0
        · exact hTo
        · exact absurd (h1.symm.trans h2) (by decide)
    · rw [ite_neg h1]
      by_cases h2 : from_s = 2
      · rw [ite_pos h2, ite_zero_one_eq_one_iff]
        constructor
        · intro hTo
          exact Or.inr (Or.inr ⟨h2, hTo⟩)
        · intro hDisj
          rcases hDisj with ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨_, hTo⟩
          · exact absurd h0' h0
          · exact absurd h1' h1
          · exact hTo
      · rw [ite_neg h2]
        constructor
        · intro hEq
          exact absurd hEq (by decide)
        · intro hDisj
          rcases hDisj with ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2', _⟩
          · exact absurd h0' h0
          · exact absurd h1' h1
          · exact absurd h2' h2

/-- Terminal states (`3 = Verified`, `4 = Declined`, `5 = Failed`) are absorbing:
no outgoing transition is ever admitted. -/
theorem drop_transition_terminal_states_absorbing (from_s to_s : Int)
    (hTerm : from_s = 3 ∨ from_s = 4 ∨ from_s = 5) :
    dropTransition from_s to_s = 0 := by
  rcases hTerm with rfl | rfl | rfl <;> rfl

/-- Fail-closed out-of-range guard: any state outside `[0, 5]` returns `0`. -/
theorem drop_transition_out_of_range_fail_closed (from_s to_s : Int)
    (hOor : from_s < 0 ∨ from_s ≥ 6 ∨ to_s < 0 ∨ to_s ≥ 6) :
    dropTransition from_s to_s = 0 := by
  unfold dropTransition
  by_cases h0 : from_s = 0
  · rw [ite_pos h0]
    have hTo : ¬ (to_s = 1 ∨ to_s = 4 ∨ to_s = 5) := by omega
    exact ite_neg hTo
  · rw [ite_neg h0]
    by_cases h1 : from_s = 1
    · rw [ite_pos h1]
      have hTo : ¬ (to_s = 2 ∨ to_s = 5) := by omega
      exact ite_neg hTo
    · rw [ite_neg h1]
      by_cases h2 : from_s = 2
      · rw [ite_pos h2]
        have hTo : ¬ (to_s = 3 ∨ to_s = 5) := by omega
        exact ite_neg hTo
      · exact ite_neg h2

/-- Strict monotonic progression (DAG acyclicity): every legal transition strictly
increases the state ordinal, forbidding self-loops and backward state regressions. -/
theorem drop_transition_strictly_increasing (from_s to_s : Int)
    (hLegal : dropTransition from_s to_s = 1) :
    from_s < to_s := by
  rw [drop_transition_exact_legal_set] at hLegal
  omega

/-- Binary decision range: `dropTransition` only ever returns `0` or `1`. -/
theorem drop_transition_range_binary (from_s to_s : Int) :
    dropTransition from_s to_s = 0 ∨ dropTransition from_s to_s = 1 := by
  unfold dropTransition
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · split
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Or.inl rfl

#print axioms drop_transition_exact_legal_set
#print axioms drop_transition_terminal_states_absorbing
#print axioms drop_transition_out_of_range_fail_closed
#print axioms drop_transition_strictly_increasing
#print axioms drop_transition_range_binary

end FleetOnixMeshFsmProof
