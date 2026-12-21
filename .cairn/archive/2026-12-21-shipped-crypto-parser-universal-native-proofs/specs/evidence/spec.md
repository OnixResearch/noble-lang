# Honest evidence separation for concrete vectors vs universal native proofs

## ADDED Requirements

### Requirement: UNIVNAT-EVID-01
r[UNIVNAT-EVID-01]

Release evidence ledgers and `ClaimRegistry` exports MUST record `ConcreteVectorRun`, `AbstractOracleComposition`, `FixedHarnessUniversal`, and `RelocatableUniversalNative` as distinct closed variants, forbidding promotion of any concrete-vector, abstract-oracle, or fixed-harness theorem to `RelocatableUniversalNative` release credit.

#### Scenario: UNIVNAT-CASE-05 fixed-harness or oracle theorem rejected for universal native claim

- GIVEN a `ClaimRegistry` entry referencing an abstract-oracle composition or fixed-address harness theorem
- WHEN `noble-pcc check-claim-registry` validates a release target requiring `RelocatableUniversalNative`
- THEN validation fails closed with an explicit variant-mismatch diagnostic
