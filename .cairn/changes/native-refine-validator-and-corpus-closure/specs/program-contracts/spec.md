# Annotation-driven VCGen discharge replacing hand-written loop invariants

## ADDED Requirements

### Requirement: NATVAL-VCGEN-01
r[NATVAL-VCGEN-01]

Consumer-owned VC generation (`NobleNssaVcGen` + `crates/noble-verify-core/src/vcgen_refine_pipeline.rs` + `noble-witness-check certify-native-refine`) MUST compile `@pre`, `@post`, and `@inv` loop annotations from `.nssa` source into Merkle-pinned Lean 4.35 VC obligations whose discharge establishes both region safety and functional postconditions without per-function hand-written Lean binary proofs, while strictly keeping `noble check` / `noble-rust-to-nssa` precheck labeled `static_preflight_only` (`execution_admitted: false`).

#### Scenario: NATVAL-CASE-04 annotated bounded loop certified without bespoke Lean

- GIVEN an unseen `.nssa` kernel annotated with `@pre`, `@post`, and `@inv`
- WHEN compiled with `noble-lower` and certified via `noble-witness-check certify-native-refine`
- THEN consumer-owned VCGen + `NobleNativeRefine` discharges safety, closed-form instruction bound, and postcondition equality under compiled-in Merkle pins, while a mutated `@inv` that violates loop preservation fails closed
