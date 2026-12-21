/-!
# FleetAntiLockoutProof — Machine-Checked Lean 4 Proof for `onixos_rescue_guard.nssa`

Formalizes the OnixOS Anti-Lockout Invariant Kernel (`kernels/fleet/onixos_rescue_guard.nssa`)
over its exact 64-byte structured mutation descriptor and proves all 4 OnixOS Anti-Lockout
Safety Laws with zero `sorry`, zero `axiom`, zero `native_decide`, and zero `bv_decide`.

Decision codes (exact match to `kernels/fleet/onixos_rescue_guard.nssa`):
- `0`  : `ALLOW`
- `-1` : `E_BAD_LEN` / invalid `mutation_kind` (`∉ 1..=4`)
- `-2` : `E_ALLOWLIST_WEAKENED` (`(protected_allowlist_mask &&& 0x3F) ≠ 0x3F`)
- `-3` : `E_PROTECTED_RESCUE_TARGETED` (`(target_disable_mask &&& protected_allowlist_mask) ≠ 0`)
- `-4` : `E_INSUFFICIENT_RESCUE_CHANNELS` (`remaining_rescue_channels < 2`)
- `-5` : `E_GC_PROTECTED_GEN` (`gc_targets_blessed_or_current ≠ 0`)
- `-6` : `E_NO_ROLLBACK_WATCHDOG` (`mutation_kind ≠ 3 ∧ has_boot_bless_watchdog ≠ 1`)
- `-7` : `E_QUORUM_LOCKOUT` (`iphone_se_quorum_preserved ≠ 1`)
- `-8` : `E_NONZERO_RESERVED` (`(reserved_zero ||| flags) ≠ 0`)

## Scope (audit L1/L2, 2026-12-20)

The `eval…` function below is a hand-written Lean model of the `.nssa` kernel. Nothing in
Lean connects it to the `.nssa` program, the StoreWorld semantics or either ISA's bytes; the
model/kernel correspondence is differential-test evidence only. The laws are input validation
over request fields the caller supplies (signature flags, shard IDs, clocks, nonces, digests,
channel counts); a security claim about what those fields measure needs a composition theorem
with whatever produces them.
-/

namespace FleetAntiLockoutProof

/-- Exact 64-byte request descriptor + length & flags arguments for `onixos_rescue_guard`. -/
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
  flags : UInt64
  deriving DecidableEq, Repr

/-- Hand-written model of `kernels/fleet/onixos_rescue_guard.nssa` (not linked to its bytes).
Nonzero `%flags` is rejected fail-closed with `-8` (`E_NONZERO_RESERVED`).
Uses propositional `=` / `≠` / `∧` (matching `FleetQuorumAuthProof`) so the compiled kernel
term avoids `Std.Packages.LinearPreorderOfLEArgs` / `Lean.Syntax` auto-params and replays
purely inside `#![no_std]` `NoStdLeanKernel`. -/
def evalRescueGuard (inp : RescueGuardInput) : Int :=
  if inp.req_len ≠ 64 then
    -1
  else if ¬ (1 ≤ inp.mutation_kind ∧ inp.mutation_kind ≤ 4) then
    -1
  else if (inp.protected_allowlist_mask &&& 0x3F) ≠ 0x3F then
    -2
  else if (inp.target_disable_mask &&& inp.protected_allowlist_mask) ≠ 0 then
    -3
  else if ¬ (2 ≤ inp.remaining_rescue_channels) then
    -4
  else if inp.gc_targets_blessed_or_current ≠ 0 then
    -5
  else if inp.mutation_kind ≠ 3 ∧ inp.has_boot_bless_watchdog ≠ 1 then
    -6
  else if inp.iphone_se_quorum_preserved ≠ 1 then
    -7
  else if (inp.reserved_zero ||| inp.flags) ≠ 0 then
    -8
  else
    0

private theorem ite_neg_eq_zero {p : Prop} [d : Decidable p] {k : Int} {rest : Int}
    (hk : k ≠ 0) (h : (if p then k else rest) = 0) : ¬ p ∧ rest = 0 := by
  cases d with
  | isTrue _ => exact absurd h hk
  | isFalse hnp => exact ⟨hnp, h⟩

/-- Law 1: Any admitted mutation preserves all 6 mandatory rescue allowlist bits (`0x3F`,
including bit 5 `offline-fido2-slot`) and never disables any bit in the protected allowlist. -/
theorem rescue_guard_admitted_preserves_allowlist (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    (inp.protected_allowlist_mask &&& 0x3F) = 0x3F ∧
    (inp.target_disable_mask &&& inp.protected_allowlist_mask) = 0 := by
  unfold evalRescueGuard at h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨hAllow, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨hOverlap, _⟩ := ite_neg_eq_zero (by decide) h
  exact ⟨Decidable.of_not_not hAllow, Decidable.of_not_not hOverlap⟩

/-- Law 2: Any admitted mutation leaves at least 2 reachable rescue channels. -/
theorem rescue_guard_admitted_preserves_two_channels (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    inp.remaining_rescue_channels >= 2 := by
  unfold evalRescueGuard at h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨hCh, _⟩ := ite_neg_eq_zero (by decide) h
  exact Decidable.of_not_not hCh

/-- Law 3a: No admitted mutation may GC a blessed or currently booted generation. -/
theorem rescue_guard_admitted_forbids_gc_blessed (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    inp.gc_targets_blessed_or_current = 0 := by
  unfold evalRescueGuard at h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨hGc, _⟩ := ite_neg_eq_zero (by decide) h
  exact Decidable.of_not_not hGc

/-- Law 3b: Any admitted non-GC mutation (`DEPLOY_SWITCH=1`, `CONTAINMENT_ACTION=2`,
or `FIREWALL_REWRITE=4`, i.e. `mutation_kind ≠ 3`) requires an armed boot-bless
auto-rollback watchdog (`has_boot_bless_watchdog = 1`). -/
theorem rescue_guard_non_gc_requires_watchdog (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) (hNotGc : inp.mutation_kind ≠ 3) :
    inp.has_boot_bless_watchdog = 1 := by
  unfold evalRescueGuard at h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨hWd, _⟩ := ite_neg_eq_zero (by decide) h
  exact Decidable.of_not_not (fun hNe => hWd ⟨hNotGc, hNe⟩)

/-- Law 3b corollary: Any admitted `DEPLOY_SWITCH` (`mutation_kind = 1`) requires an armed
boot-bless auto-rollback watchdog (`has_boot_bless_watchdog = 1`). -/
theorem rescue_guard_deploy_requires_watchdog (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) (hDeploy : inp.mutation_kind = 1) :
    inp.has_boot_bless_watchdog = 1 :=
  rescue_guard_non_gc_requires_watchdog inp h (by rw [hDeploy]; decide)

/-- Law 4a: Any admitted mutation preserves the iPhone Secure Enclave quorum path. -/
theorem rescue_guard_preserves_iphone_se_quorum (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    inp.iphone_se_quorum_preserved = 1 := by
  unfold evalRescueGuard at h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨hQuorum, _⟩ := ite_neg_eq_zero (by decide) h
  exact Decidable.of_not_not hQuorum

/-- Law 4b + framing: Any admitted mutation has exact 64-byte length, valid mutation kind
in `1..=4`, and zero `(reserved_zero ||| flags)`. -/
theorem rescue_guard_admitted_framing (inp : RescueGuardInput)
    (h : evalRescueGuard inp = 0) :
    inp.req_len = 64 ∧ 1 ≤ inp.mutation_kind ∧ inp.mutation_kind ≤ 4 ∧
    (inp.reserved_zero ||| inp.flags) = 0 := by
  unfold evalRescueGuard at h
  have ⟨hLen, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨hKind, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨_, h⟩ := ite_neg_eq_zero (by decide) h
  have ⟨hRsv, _⟩ := ite_neg_eq_zero (by decide) h
  have hKind' := Decidable.of_not_not hKind
  exact ⟨Decidable.of_not_not hLen, hKind'.1, hKind'.2, Decidable.of_not_not hRsv⟩

/-- Non-vacuity witness: a valid `DEPLOY_SWITCH` request with `flags = 0` is admitted (`= 0`). -/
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
     reserved_zero := 0
     flags := 0 }, rfl⟩

#print axioms rescue_guard_admitted_preserves_allowlist
#print axioms rescue_guard_admitted_preserves_two_channels
#print axioms rescue_guard_admitted_forbids_gc_blessed
#print axioms rescue_guard_non_gc_requires_watchdog
#print axioms rescue_guard_deploy_requires_watchdog
#print axioms rescue_guard_preserves_iphone_se_quorum
#print axioms rescue_guard_admitted_framing
#print axioms rescue_guard_non_vacuous

end FleetAntiLockoutProof
