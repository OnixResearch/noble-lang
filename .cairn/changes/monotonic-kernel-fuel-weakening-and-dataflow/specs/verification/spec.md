# Proved fuel monotonicity and environment weakening for `NoStdLeanKernel`

## ADDED Requirements

### Requirement: MONOKERN-FUEL-01
r[MONOKERN-FUEL-01]

`LeanExportCicSpec` and `NoStdLeanKernel` MUST carry machine-checked proofs of: (1) **environment weakening** across arbitrary valid `NLD1` delta extensions (`HasType E Γ e T ∧ Extends E E' ==> HasType E' Γ e T`), and (2) **fuel monotonicity** (`verifyExport dag fuel1 root = ok cert ∧ fuel1 <= fuel2 ==> verifyExport dag fuel2 root = ok cert`), strictly distinguishing out-of-fuel (`none`) from definitional inequality (`some false`) in memoization caches.

#### Scenario: MONOKERN-CASE-01 fuel increase and chained NLD1 overlay preserve exact verdict

- GIVEN a verified `NLD1` export accepted at `fuel1` on `BaseEnvCheckpoint E_0`
- WHEN replayed at any `fuel2 >= fuel1` or under any valid non-shadowing extension `E_1 ⊇ E_0`
- THEN acceptance and inferred theorem type are preserved identically by `verifyExport_fuel_monotone` and `hasType_weakening`, while an out-of-fuel run at `fuel0 < fuel1` never poisons cached `is_def_eq` entries
