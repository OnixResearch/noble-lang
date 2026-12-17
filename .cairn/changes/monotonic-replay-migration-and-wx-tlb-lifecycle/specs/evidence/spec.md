# Lifecycle monotonicity evidence classification

## ADDED Requirements

### Requirement: MONOLIFE-EVID-01
r[MONOLIFE-EVID-01]

Release receipts claiming anti-rollback, single-use migration, or multi-core W^X hot-swap safety MUST bind exact triple-kernel Lean 4.35 and Verus theorem identifiers for `MONOLIFE-NONCE-01`, `MONOLIFE-MIGR-01`, and `MONOLIFE-WXTLB-01`, strictly separating abstract spec-only monotonicity (`NoblePddbAeadSpec`) from native-byte crash-recovery monotonicity (`NobleNativeNonceEpochMonotone`).

#### Scenario: MONOLIFE-CASE-04 spec-only nonce proof cannot claim native crash-safe anti-rollback

- GIVEN a release claim referencing only `NoblePddbAeadSpec` without `NobleNativeNonceEpochMonotone`
- WHEN audited by `noble-pcc check-claim-registry` for native persistent-storage anti-rollback
- THEN validation fails closed rather than promoting spec-level monotonicity to native-byte credit
