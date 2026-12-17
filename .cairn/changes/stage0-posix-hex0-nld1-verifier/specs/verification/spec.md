# Diverse Double-Checking parity with a 357-byte-rooted kernel

## ADDED Requirements

### Requirement: STG0-DDC-01
r[STG0-DDC-01]

When `Stage0Hex0VerifiedChecker` provenance is claimed in `ClaimRegistry` or a release receipt, the exact `NLD1` export and `.npkg`/`.nsto` artifact MUST achieve `100%` accept/reject agreement between the `hex0`-bootstrapped `stage0-nld1-check` binary and Noble's hosted multi-kernel checkers (`NoStdLeanKernel`, `nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`), neutralizing single-toolchain Trusting-Trust compromises across `rustc`, `LLVM`, `gcc`, and `Lean`.

#### Scenario: STG0-CASE-03 diverse 5-kernel agreement on genuine NLD1 release proof

- GIVEN a genuine `NLD1` export (`NobleMemFillComplete` and release bundle symbols)
- WHEN checked by `stage0-nld1-check`, `NoStdLeanKernel`, `nanoda_bin`, `con-ron`, and `leanchecker-paranoid` via `workflows/noble-stage0-checker.ncl`
- THEN all 5 independent checkers accept the genuine proof and all 5 reject a 1-bit tampered proof or forged axiom digest
