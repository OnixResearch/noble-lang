# Lattice-monotone static analysis transfer functions

## ADDED Requirements

### Requirement: MONOKERN-LATTICE-01
r[MONOKERN-LATTICE-01]

The loop role/provenance analyzer (`os_roles.rs`) and constant-time secret-taint analyzer (`rewrite_opt.rs`) MUST delegate state joins and transfer functions to Verus-verified `dataflow_lattice_core` with machine-checked semilattice axioms, transfer-function monotonicity (`s1 ⊑ s2 ==> F(s1) ⊑ F(s2)`), and finite-height Kleene convergence bounds.

#### Scenario: MONOKERN-CASE-02 monotone CT taint and role analysis converges deterministically

- GIVEN an arbitrary bounded loop CFG with nested `break_if` and secret inputs
- WHEN analyzed by `dataflow_lattice_core`
- THEN fixed-point iteration terminates within the proved lattice-height bound at the unique least fixed point, matching `NobleDataflowMonotone.lean`
