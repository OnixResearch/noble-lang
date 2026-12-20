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
-/

namespace FleetOnixMeshFsmProof

/-- Exact functional semantics of `onix_mesh_drop_transition` in
`kernels/fleet/onix_mesh_drop_fsm.nssa`. Returns `1` iff `(from_s, to_s)` is a legal
FSM edge, and `0` otherwise. -/
def dropTransition (from_s to_s : Int) : Int :=
  if from_s == 0 then
    if to_s == 1 || to_s == 4 || to_s == 5 then 1 else 0
  else if from_s == 1 then
    if to_s == 2 || to_s == 5 then 1 else 0
  else if from_s == 2 then
    if to_s == 3 || to_s == 5 then 1 else 0
  else
    0

/-- Exact characterization of all legal Onix Mesh Drop FSM transitions. -/
theorem drop_transition_exact_legal_set (from_s to_s : Int) :
    dropTransition from_s to_s = 1 ↔
      (from_s = 0 ∧ (to_s = 1 ∨ to_s = 4 ∨ to_s = 5)) ∨
      (from_s = 1 ∧ (to_s = 2 ∨ to_s = 5)) ∨
      (from_s = 2 ∧ (to_s = 3 ∨ to_s = 5)) := by
  unfold dropTransition
  by_cases h0 : from_s = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
      true_and, Int.reduceEq, false_and, or_false]
    split <;> rename_i hTo
    · simp only [true_iff]
      rcases hTo with (rfl | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · simp only [Int.zero_ne_one, false_iff]
      intro hOr
      apply hTo
      rcases hOr with rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
  · by_cases h1 : from_s = 1
    · subst h1
      simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        Bool.or_eq_true, beq_iff_eq, Int.reduceEq, false_and, true_and, false_or, or_false]
      split <;> rename_i hTo
      · simp [hTo]
      · simp [hTo]
    · by_cases h2 : from_s = 2
      · subst h2
        simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Bool.or_eq_true, beq_iff_eq, Int.reduceEq, false_and, true_and, false_or]
        split <;> rename_i hTo
        · simp [hTo]
        · simp [hTo]
      · have hb0 : (from_s == 0) = false := beq_false_of_ne h0
        have hb1 : (from_s == 1) = false := beq_false_of_ne h1
        have hb2 : (from_s == 2) = false := beq_false_of_ne h2
        simp [hb0, hb1, hb2, h0, h1, h2]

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
  split <;> rename_i h0
  · simp only [beq_iff_eq] at h0
    split <;> rename_i hTo
    · simp only [Bool.or_eq_true, beq_iff_eq] at hTo
      omega
    · rfl
  · split <;> rename_i h1
    · simp only [beq_iff_eq] at h1
      split <;> rename_i hTo
      · simp only [Bool.or_eq_true, beq_iff_eq] at hTo
        omega
      · rfl
    · split <;> rename_i h2
      · simp only [beq_iff_eq] at h2
        split <;> rename_i hTo
        · simp only [Bool.or_eq_true, beq_iff_eq] at hTo
          omega
        · rfl
      · rfl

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
  · split <;> simp
  · split
    · split <;> simp
    · split
      · split <;> simp
      · simp

#print axioms drop_transition_exact_legal_set
#print axioms drop_transition_terminal_states_absorbing
#print axioms drop_transition_out_of_range_fail_closed
#print axioms drop_transition_strictly_increasing
#print axioms drop_transition_range_binary

end FleetOnixMeshFsmProof
