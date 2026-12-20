/-!
# FleetAntiLockoutProof — Machine-Checked Lean 4 Proof for `onixos_rescue_guard.nssa`

Formalizes the OnixOS Anti-Lockout Invariant Kernel (`kernels/fleet/onixos_rescue_guard.nssa`)
over its exact 64-byte structured mutation descriptor and proves all 4 OnixOS Anti-Lockout
Safety Laws with zero `sorry`, zero `axiom`, zero `native_decide`, and zero `bv_decide`.

Decision codes (exact match to `kernels/fleet/onixos_rescue_guard.nssa`):
- `0`  : `ALLOW`
- `-1` : `E_BAD_LEN` / invalid `mutation_kind` (`∉ 1..=4`)
- `-2` : `E_ALLOWLIST_WEAKENED` (`(protected_allowlist_mask &&& 0x1F) ≠ 0x1F`)
- `-3` : `E_PROTECTED_RESCUE_TARGETED` (`(target_disable_mask &&& protected_allowlist_mask) ≠ 0`)
- `-4` : `E_INSUFFICIENT_RESCUE_CHANNELS` (`remaining_rescue_channels < 2`)
- `-5` : `E_GC_PROTECTED_GEN` (`gc_targets_blessed_or_current ≠ 0`)
- `-6` : `E_NO_ROLLBACK_WATCHDOG` (`mutation_kind = 1 ∧ has_boot_bless_watchdog ≠ 1`)
- `-7` : `E_QUORUM_LOCKOUT` (`iphone_se_quorum_preserved ≠ 1`)
- `-8` : `E_NONZERO_RESERVED` (`reserved_zero ≠ 0`)
-/

namespace FleetAntiLockoutProof

/-- Exact 64-byte request descriptor + length argument for `onixos_rescue_guard`. -/
structure RescueGuardInput where
  req_len : Int
  mutation_kind : UInt64
  protected_allowlist_mask : UInt64
  target_disable_mask : UInt64
  remaining_rescue_channels : UInt64
  gc_targets_blessed_or_current : UInt64
  has_boot_bless_watchdog : UInt64
  iphone_se_quorum_preserved : UInt64
  reserved_zero : UInt64
  deriving DecidableEq, Repr

/-- Exact functional semantics of `kernels/fleet/onixos_rescue_guard.nssa`.
Note: `%flags` is ignored by the kernel and can never weaken any anti-lockout invariant. -/
def evalRescueGuard (inp : RescueGuardInput) : Int :=
  if inp.req_len != 64 then
    -1
  else if !(1 ≤ inp.mutation_kind && inp.mutation_kind ≤ 4) then
    -1
  else if (inp.protected_allowlist_mask &&& 0x1F) != 0x1F then
    -2
  else if (inp.target_disable_mask &&& inp.protected_allowlist_mask) != 0 then
    -3
  else if !(2 ≤ inp.remaining_rescue_channels) then
    -4
  else if inp.gc_targets_blessed_or_current != 0 then
    -5
  else if inp.mutation_kind == 1 && inp.has_boot_bless_watchdog != 1 then
    -6
  else if inp.iphone_se_quorum_preserved != 1 then
    -7
  else if inp.reserved_zero != 0 then
    -8
  else
    0

/-- Law 1: Any admitted mutation preserves all 5 mandatory rescue allowlist bits (`0x1F`)
and never disables any bit in the protected allowlist. -/
theorem rescue_guard_admitted_preserves_allowlist (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    (inp.protected_allowlist_mask &&& 0x1F) = 0x1F ∧
    (inp.target_disable_mask &&& inp.protected_allowlist_mask) = 0 := by
  unfold evalRescueGuard at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i _ _ hAllow hOverlap
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hAllow hOverlap
  exact ⟨hAllow, hOverlap⟩

/-- Law 2: Any admitted mutation leaves at least 2 reachable rescue channels. -/
theorem rescue_guard_admitted_preserves_two_channels (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    inp.remaining_rescue_channels >= 2 := by
  unfold evalRescueGuard at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i _ _ _ _ hCh
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hCh
  exact hCh

/-- Law 3a: No admitted mutation may GC a blessed or currently booted generation. -/
theorem rescue_guard_admitted_forbids_gc_blessed (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    inp.gc_targets_blessed_or_current = 0 := by
  unfold evalRescueGuard at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i _ _ _ _ _ hGc
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hGc
  exact hGc

/-- Law 3b: Any admitted `DEPLOY_SWITCH` (`mutation_kind = 1`) requires an armed
boot-bless auto-rollback watchdog (`has_boot_bless_watchdog = 1`). -/
theorem rescue_guard_deploy_requires_watchdog (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) (hDeploy : inp.mutation_kind = 1) :
    inp.has_boot_bless_watchdog = 1 := by
  unfold evalRescueGuard at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i _ _ _ _ _ _ hWd
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hWd
  exact hWd hDeploy

/-- Law 4a: Any admitted mutation preserves the iPhone Secure Enclave quorum path. -/
theorem rescue_guard_preserves_iphone_se_quorum (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    inp.iphone_se_quorum_preserved = 1 := by
  unfold evalRescueGuard at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i _ _ _ _ _ _ _ hQuorum
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hQuorum
  exact hQuorum

/-- Law 4b + framing: Any admitted mutation has exact 64-byte length, valid mutation kind
in `1..=4`, and zero reserved field. -/
theorem rescue_guard_admitted_framing (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    inp.req_len = 64 ∧ 1 ≤ inp.mutation_kind ∧ inp.mutation_kind ≤ 4 ∧ inp.reserved_zero = 0 := by
  unfold evalRescueGuard at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hLen hKind _ _ _ _ _ _ hRsv
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hLen hRsv
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_or, Decidable.not_not] at hKind
  exact ⟨hLen, hKind.1, hKind.2, hRsv⟩

/-- Non-vacuity witness: a valid `DEPLOY_SWITCH` request is admitted (`= 0`). -/
theorem rescue_guard_non_vacuous :
    ∃ inp : RescueGuardInput, evalRescueGuard inp = 0 :=
  ⟨{ req_len := 64
     mutation_kind := 1
     protected_allowlist_mask := 0x3F
     target_disable_mask := 0x40
     remaining_rescue_channels := 3
     gc_targets_blessed_or_current := 0
     has_boot_bless_watchdog := 1
     iphone_se_quorum_preserved := 1
     reserved_zero := 0 }, rfl⟩

#print axioms rescue_guard_admitted_preserves_allowlist
#print axioms rescue_guard_admitted_preserves_two_channels
#print axioms rescue_guard_admitted_forbids_gc_blessed
#print axioms rescue_guard_deploy_requires_watchdog
#print axioms rescue_guard_preserves_iphone_se_quorum
#print axioms rescue_guard_admitted_framing
#print axioms rescue_guard_non_vacuous

end FleetAntiLockoutProof
