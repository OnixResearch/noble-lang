# Nested-loop VCGen, bitwise/slice invariants, and untrusted invariant-hint synthesis

## ADDED Requirements

### Requirement: VCGN2-NESTED-01
r[VCGN2-NESTED-01]

`NobleNssaVcGen.lean` and `vcgen_refine_pipeline/loop_vcgen.rs` MUST support nested bounded loops with lexicographic termination measures, bitwise/range scalar predicates, and slice-disjointness invariants, failing closed on non-decreasing measures or inner-loop frame escapes.

#### Scenario: VCGN2-CASE-01 nested-loop inner frame escape rejected fail-closed

- GIVEN a 2-level nested `.nssa` loop whose inner loop writes outside the outer loop's `@writes_only` slice or fails to decrease its lexicographic measure
- WHEN processed by `vcgen_refine_pipeline` and `NobleNssaVcGen`
- THEN both preflight and kernel discharge reject the kernel fail-closed with an exact error code

### Requirement: VCGN2-SYNTH-01
r[VCGN2-SYNTH-01]

An untrusted synthesizer in `crates/noble-lower/` MAY propose candidate `@inv`/`@decreases` hints, but consumer-owned `vcgen_refine_pipeline` MUST never trust hints without full Lean 4.35 / `NoStdLeanKernel` discharge (`execution_admitted: false` until kernel-checked).

#### Scenario: VCGN2-CASE-02 poisoned synthesized invariant rejected by consumer verifier

- GIVEN an untrusted synthesizer output with a subtly weakened or false `@inv` clause
- WHEN fed into `noble-witness-check certify-native-refine`
- THEN the consumer verifier rejects the poisoned invariant fail-closed and refuses admission

### Requirement: VCGN2-CORPUS-01
r[VCGN2-CORPUS-01]

At least 3 non-trivial multi-loop / bitwise corpus kernels MUST achieve end-to-end `spec_verified` certification via automated nested-loop VCGen with zero hand-written per-kernel Lean proofs, passing triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms).

#### Scenario: VCGN2-CASE-03 3 multi-loop corpus kernels certify automatically under strict 8 MiB stack

- GIVEN 3 multi-loop `.nssa` kernels compiled by `noble-lower`
- WHEN certified through `vcgen_refine_pipeline` + triple-kernel Lean 4.35
- THEN all 3 achieve `spec_verified` with zero hand-written per-kernel Lean and `< 8 MiB` `nanoda_bin` stack
