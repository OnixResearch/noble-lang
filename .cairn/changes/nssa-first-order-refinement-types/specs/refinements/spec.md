# First-order inline refinement types, refinement aliases, and POD field invariants for `.nssa`

## ADDED Requirements

### Requirement: NREF-SYNTAX-01
r[NREF-SYNTAX-01]

`crates/noble-ssa-ast` and `crates/noble-verify-core` MUST support first-order `@type <Alias> = <Prim|Alias> where <pred>` declarations, inline parameter/return refinements, and POD struct field invariants with canonical inclusion in `spec_id`/`contract_id` BLAKE3 digests.

#### Scenario: NREF-CASE-01 chained refinement alias and POD struct field invariant parse and hash deterministically

- GIVEN a `.nssa` module defining `@type Port = u64 where 1 <= self && self <= 65535`, `@type PrivPort = Port where self <= 1023`, and a POD struct carrying a `PrivPort` field
- WHEN parsed and hashed by `noble-ssa-ast` and `vcgen_refine_pipeline`
- THEN both aliases expand deterministically with capture-avoiding binder renaming and any change to a predicate changes `contract_id`

### Requirement: NREF-DESUGAR-01
r[NREF-DESUGAR-01]

Refinement desugaring MUST reject alias cycles (`E_REFINE_ALIAS_CYCLE`), binder capture, and non-first-order/impure predicates fail-closed, and MUST emit zero runtime overhead in lowered native machine code.

#### Scenario: NREF-CASE-02 cyclic refinement alias and impure predicate rejected fail-closed

- GIVEN a `.nssa` file with a cyclic `@type A = B where ...; @type B = A where ...` or a predicate referencing mutable memory/calls
- WHEN checked by `vcgen_refine_pipeline`
- THEN desugaring fails closed with `E_REFINE_ALIAS_CYCLE` / `E_REFINE_UNSUPPORTED_PRED` before compilation or certification

### Requirement: NREF-SOUND-01
r[NREF-SOUND-01]

`NobleNssaVcGen.lean` MUST prove desugaring soundness (every constructor/updater/`call_sw` passing desugared VCs preserves all field and alias invariants) under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms), with negative controls rejecting forged unvalidated values (`E_REFINE_INVARIANT_FORGERY`).

#### Scenario: NREF-CASE-03 passing raw unvalidated u64 to PrivPort parameter fails closed

- GIVEN a caller passing an unvalidated `u64` (e.g., `0` or `8080`) into a callee expecting `PrivPort`
- WHEN checked by `vcgen_refine_pipeline` and `NobleNssaVcGen`
- THEN admission fails closed with `E_REFINE_INVARIANT_FORGERY` while a validated branch (`1 <= x && x <= 1023`) discharges cleanly
