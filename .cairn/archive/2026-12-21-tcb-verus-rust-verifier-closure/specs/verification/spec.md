# Verus gate ratchets and Vermilion zero-Z3 expansion

## ADDED Requirements

### Requirement: TCBVER-GATE-01
r[TCBVER-GATE-01]

Every Verus-verified Rust TCB module MUST be guarded against silent contract weakening, AST bypasses, and aggregate coverage masking.

- **Monotonic verification & pin ratchets:** `cargo xtask verify-verus` MUST enforce a strictly increasing verified-item floor (`> 949`), full crate verification (`is-verifying-entire-crate == true`), and exact reviewed-property token pins via `verus-ast-audit --strict-pin-tokens`.
- **Per-module Vermilion accounting:** `cargo xtask verify-vermilion-core` MUST track exact per-module membership, non-empty audited obligation counts, and measured solver provenance across all userland Verus TCB modules; any single module failure or silent drop MUST fail the aggregate gate.

#### Scenario: TCBVER-CASE-03 weakened Verus postcondition fails pinned closure gate

- GIVEN a mutated `pqc_lms_core` or `receipt_admit_core` file where a single `ensures` clause is weakened while Verus still reports `0` errors
- WHEN `cargo xtask verify-verus` runs
- THEN the `verus-reviewed-properties` / `verus-ast-audit --strict-pin-tokens` check fails closed before admission or release
