# Vein Lean 4.35 fleet theorem index, `--extract-lean` hoisting, and Verus/Vermilion FCIS automation

## ADDED Requirements

### Requirement: VEINP-INDEX-01
r[VEINP-INDEX-01]

`workflows/noble-vein-proof-index.ncl` MUST build a deterministic multi-language (`rust,lean`) verified fleet index over `verification/gpu-lower/proofs/` (including elaborated `Lean.Expr` JSON) and `crates/noble-pcc-{elf-,}core/`, enabling `vein mcp` (`vein_find_similar`) to retrieve sound `proof_template` hits with `0` stray `.olean`s in `proofs/`.

#### Scenario: VEINP-CASE-01 vein mcp retrieves sound Lean proof template from Noble's 221-module corpus

- GIVEN the built Noble verified fleet index over `verification/gpu-lower/proofs/`
- WHEN queried via `vein mcp` (`vein_find_similar`, `language=lean, unit_filter=statement`) with an AArch64 or monotonicity goal
- THEN `vein mcp` returns ranked, sound `proof_template` hits from existing verified Noble modules and `check-tcb-hygiene` confirms `0` stray `.olean`s

### Requirement: VEINP-HOIST-01
r[VEINP-HOIST-01]

Duplicated Lean helper lemmas hoisted via `vein --extract-lean` MUST pass triple-kernel Lean 4.35 replay (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms) and `noble-ci-gates lean-core-uniqueness` (`0` violations).

#### Scenario: VEINP-CASE-02 hoisted Lean helper module preserves triple-kernel and uniqueness invariants

- GIVEN duplicated helper lemmas across active Noble Lean proof modules
- WHEN extracted via `vein --extract-lean` and checked by triple-kernel Lean 4.35 + `lean-core-uniqueness`
- THEN all 3 independent kernels pass with `0` native axioms and `lean-core-uniqueness` reports `0` violations

### Requirement: VEINP-VERM-01
r[VEINP-VERM-01]

Vein's `--audit-architecture` + `--verify-vermilion` pipeline MUST audit all 5 daemon shells + `crates/noble-pcc` for extractable pure cores and verify synthesized Verus/Vermilion harnesses with `cargo xtask verify-verus` (`0` errors) and `verify-vermilion-core`.

#### Scenario: VEINP-CASE-03 FCIS architecture audit and Vermilion harness verification pass cleanly

- GIVEN the Noble workspace crates and 5 standalone tools
- WHEN `workflows/noble-vein-proof-index.ncl` runs `--audit-architecture` and Vermilion verification
- THEN pure-core carving recommendations are emitted deterministically and all verified Verus/Vermilion harnesses pass with `0` errors
